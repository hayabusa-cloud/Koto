# Koto Repository Index

Start with [one penalty kick](README.md#a-two-player-penalty-kick), then [follow the keeper](KOTO.md#from-one-kick-to-a-match) across a match. The [examples](examples/INDEX.md) show what to run. The [realization guides](realization/INDEX.md) explain the conditions under which each implementation preserves the protocol.

| Task | Start here |
| --- | --- |
| Write and check a participant | [Source syntax](compiler.md#source-language) · [CLI commands](tooling.md#workflow) |
| Prove a local rule and check a revision | [Declare a service](realization/roles.md#check-a-service) · [Keep the original laws](realization/roles.md#change-an-implementation) |
| Change a rule with a coding agent | [Choose the context](intake.md#give-a-coding-agent-one-decision) · [Run both versions](examples/penalty-kick/gate.md) · [Measure the work](architecture.md#the-cost-of-a-rule-change) |
| Find out which participants can communicate | [Infer peers](realization/linking.md) · [Link named roles](tooling.md#inference-and-protocol-linking) |
| Check a host recording | [Record and replay a vote](examples/lobby/README.md#checking-a-recorded-room) · [Choose a replay command](tooling.md#replay-and-hand-off-work) |
| Generate code for an application | [Choose a target](README.md#generate-server-and-client-code) · [Build a Go service and two clients](README.md#generate-a-go-service-and-two-clients) |
| Verify a saved build | [Replay the image and proof](realization/endpoint-ir.md#export-and-replay) · [Check instruction addresses](realization/endpoint-ir.md#check-an-installed-layout) · [Verify generated code](tooling.md#generate-code) |
| Follow a game rule into Go | [Carry a key between visits](README.md#carry-a-key-between-visits) · [Check the compiled role](examples/framed/README.md#compile-and-run-the-gate) |
| Change a running game | [Replace a role](realization/role-guards.md) · [Keep pending replies](examples/ports/handoff.md) · [Change routes mid-round](examples/framed/README.md#change-routes-with-an-award-in-flight) |
| Investigate a pending operation | [Trace a buffer](intake.md#follow-a-buffer-through-an-exchange) · [Inspect a running game](realization/ports.md#check-a-running-game) |
| Check a formal claim | [Kernel](kernel.md) · [Lean results and assumptions](correspondence.md) · [Run the checks](validation.md) |

## Specification

| Document | Purpose |
|----------|---------|
| [Finite protocols](realization/ports.md) | Link independently checked participants and follow one token across a handoff |
| [Systems architecture](architecture.md) | Follow a decision from a local rule to a running host, including pending work at handoff |
| [Realization interface](realization/contract.md) | Conditions for composing implementations and replacing them during execution |
| [Kernel](kernel.md) | Core judgment, semantic planes, admission requirements, and companion order |
| [Notation](notation.md) | Symbols, sorts, judgment expansion, and notation constraints |
| [Syntax](syntax.md) | Values, computations, sessions, operations, and term grammar |
| [Typing](typing.md) | Value, effect, resource, and session rules |
| [Reduction](reduction.md) | Source steps, frontiers, and endpoint behavior |
| [Notation companions](notation/INDEX.md) | Meta-level helpers and target notation |
| [Effect signatures](syntax/INDEX.md) | Operation signatures and resource flow |
| [Coeffect typing](typing/INDEX.md) | Contextual observation and runner typing |
| [Metatheory](metatheory/INDEX.md) | Properties, logical relations, sessions, and proof guardrails |
| [Realization](realization/INDEX.md) | Staging, runners, compilation, abstraction, and middleware |

## Use and Verification

| Document | Purpose |
|----------|---------|
| [Installation](README.md#installation) | Install the CLI, select the Lean toolchain and check your setup. [Add the Go runtime to a server](AGENTS.md#install-the-host-runtime). |
| [Using Koto](intake.md) | Modeling procedure and target correspondence |
| [Developer tools](tooling.md) | Build standalone commands, format source, diagnose tools, and consume JSON results |
| [Compiler](compiler.md) | Source grammar, CLI, concrete Go bindings, certificates, and trust boundary |
| [Peer discovery](realization/discovery.md) | Derive [which changes have to wait](realization/discovery.md#which-changes-have-to-wait) and [check the order the host applied](realization/discovery.md#did-the-host-follow-the-plan) |
| [One answer for two rooms](realization/placement.md) | Choose what each observer sends and recover both reports after a change of plans |
| [Recurring roles](realization/roles.md) | Service contracts, pure reductions, named states, invariants and live replacement |
| [Changing the scoreboard](realization/role-memory.md) | Retain just enough history to answer a new question after a change of view |
| [Live role changes](realization/role-guards.md) | Derive when a replacement is safe, which participants must report and which FIFO sizes remain valid |
| [Compiling a change into branches](realization/role-branches.md) | Ask only the next relevant participant and verify the order and cost of the tests |
| [Retaining local reports](realization/retained-reports.md) | Decide what a site can forget before the next revision or change of partner |
| [Replanning a round](realization/exchanges.md) | How later exchanges determine what to save and when to ask again |
| [Validation](validation.md) | Standalone acceptance, prerequisites, and static checks |
| [Request lifetimes](realization/lifetime.md) | Checked loan ledger, terminal-event necessity, copied completion batches and urex correspondence |
| [Outstanding permissions](realization/admission.md) | Check whether delayed grants can still authorize a borrow after the last completion |
| [Release across lanes](realization/retirement.md) | Derive the required progress of each lender, a minimum-read check and its residual after handoff |
| [Causal receipts](realization/causality.md) | Determine when one lane’s progress certifies another lane’s terminal events |
| [Source execution and loans](realization/execution.md) | Coupled preservation, finite trace checker, and capture assumptions |
| [Conditional polling bounds](realization/progress.md) | Retry budgets, prefix composition, completion and charge bounds |
| [Received-value branching](realization/branching.md) | Source bindings, conditionals, Lean semantics, recovered control graphs and exact returned values |
| [Typed peer synthesis](correspondence.md#which-conversations-can-a-typed-peer-observe) | Which conversations a finite peer can exercise at a live or closed session exit |
| [Substitution across a live cut](correspondence.md#when-may-another-component-continue-on-the-session) | One closing continuation characterizes all typed continuation and peer experiments for finite normalized roles |
| [Checked specialization](realization/specialization.md) | Source bindings and conditions connected to finite graph execution |
| [Rules](rules/INDEX.md) | Modeling, target, runtime, and workflow constraints |
| [Workflows](skills/INDEX.md) | Design, analysis, research, review, and verification |
| [Examples](examples/INDEX.md) | Worked demonstrations |
| [Checked fragment](correspondence.md) | Exact mechanized scope, source correspondence, theorem map, and limits |
| [Proof library](Proof.lean) | Core model, [saved-stack composition](Proof/SavedStack.lean), lowering, preservation, and executable cases |
| [Proof audit](Proof/Audit.lean) | Exhaustive project-theorem and transitive-axiom gate |
| [Lean proofs](rules/workflow/proofs.md) | Local proof layout, build commands, and acceptance requirements |

The Lean project pins 4.35.0 and uses only its bundled libraries. Claims outside the named fragment remain obligations.

## Project and Rationale

| Document | Purpose |
|----------|---------|
| [README](README.md) | Project introduction and status |
| [Overview](KOTO.md) | Kernel and scope |
| [Authority](authority.md) | Specification precedence and evidence |
| [Koto guide](AGENTS.md) | Install the CLI and host runtime, check a first protocol, and validate changes |
| [Notes](notes/INDEX.md) | Design rationale |
| [References](refs/INDEX.md) | Source provenance |
| [License](LICENSE) | MIT license |

## Contributing to Koto

Read these files in order before changing Koto itself.

1. [README.md](README.md)
2. [KOTO.md](KOTO.md)
3. [INDEX.md](INDEX.md)
4. [authority.md](authority.md)
5. [intake.md](intake.md)
6. [kernel.md](kernel.md)
7. [notation.md](notation.md)
8. [metatheory/properties.md](metatheory/properties.md)
9. [rules/workflow/reasoning.md](rules/workflow/reasoning.md)
10. [rules/workflow/operational-support.md](rules/workflow/operational-support.md)
11. [rules/workflow/two-world.md](rules/workflow/two-world.md)
12. [rules/runtime/packages.md](rules/runtime/packages.md)
13. [rules/INDEX.md](rules/INDEX.md)
14. [skills/INDEX.md](skills/INDEX.md)
15. [examples/INDEX.md](examples/INDEX.md)
16. [notes/INDEX.md](notes/INDEX.md)
17. [refs/INDEX.md](refs/INDEX.md)
18. [rules/workflow/proofs.md](rules/workflow/proofs.md)

### Editing

- Preserve the declared calculus, assumptions, and source-to-target correspondence. Keep mathematical statements precise and navigation concise.
- Use mathematical notation for syntax, judgments, rules and equations. Explain what a rule means, when it applies and how to check it in ordinary English.
- Keep product documentation self-contained, with local references in this repository and source provenance in `refs/`.
- Keep Koto's Lean sources, project configuration, correspondence, and audit self-contained under the [proof policy](rules/workflow/proofs.md).
- Update affected indexes and links. Distinguish declared obligations from checked theorems.
- Describe behavior, proof assumptions, and checks readers can reproduce. Keep development logs, review dates, and local benchmark reports out of distributed files. Use publication dates and source versions to identify references.
- Preserve the license unless license changes are explicitly requested.
- Verify the complete distribution before claiming publication completeness. A Git snapshot contains only tracked files.
