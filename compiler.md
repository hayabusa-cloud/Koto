# Koto Compiler

An endpoint describes one participant’s next action and what it still owns. Choose how the generated code will interact with its host.

| Starting point | Command | Who drives I/O? |
| --- | --- | --- |
| A client or server event loop | [`koto target`](realization/endpoint-ir.md#project-to-a-host-driven-target) | The host reads the next action, performs it and reports the result. |
| A Go host with concrete methods | [`koto compile`](#concrete-host-contract) | The host calls `Step`, which invokes the bound methods directly. |
| A group of named `protocol` endpoints | [`koto link -protocol -role`](realization/ports.md#compile-a-linked-role) | The host drives a portable endpoint, or a generated Go worker runs on `urex` with the selected transport. |

Both `koto target` and `koto compile` accept endpoint source or a saved instruction graph. Use [`koto ir`](realization/endpoint-ir.md#export-and-replay) when you want to keep a particular graph and its Lean proof. To generate a linked role, supply the group’s manifest so the compiler can resolve the peers.

The compiler supports [finite sequencing](correspondence.md) (`F_seq`), [received values and conditionals](realization/branching.md) (`F_branch`), [finite protocols](realization/ports.md) with structured messages and delegation, and [recurring roles](realization/roles.md) for stateful sessions. The tools use the Go standard library and the pinned Lean toolchain.

## Source Language

Use the following grammar for sequencing and branching. A file starting with `protocol` uses [ordered sums and products](realization/ports.md#one-decision-per-message) and commits a whole message in one action. A file starting with `role` uses the [recurring grammar](realization/roles.md#source-forms). It adds nominal enums, records, pure functions, named states, invariants and checked recurrence. Host bindings see the individual bits of a message.

```text
program  ::= resource* "session" session ";" body
body     ::= action* ("return" value ";"
           | "if" value "{" body "}" "else" "{" body "}"
           | "let" "(" params ")" "=" "if" value edge "else" edge ";" body)
params   ::= param ("," param)*
param    ::= identifier ":" (type | "fd" | "buffer")
edge     ::= "{" "(" value ("," value)* ")" "}"
resource ::= "resource" ("fd" | "buffer") identifier ";"
session  ::= "none" | ("!" type "." | "?" type ".")* "end"
action   ::= "send" value ";" | "recv" type ("as" identifier)? ";"
           | "let" identifier "=" value ";" | "close" ";" | "release" identifier ";"
type     ::= "Unit" | "Bool"
value    ::= conjunction ("||" conjunction)*
conjunction ::= comparison ("&&" comparison)*
comparison  ::= unary (("==" | "!=") unary)*
unary    ::= "!" unary | "()" | "true" | "false" | identifier | "(" value ")"
```

A tuple binding selects arguments for the following body. Each edge supplies one argument per parameter, in declaration order. An owned parameter takes a resource name. When both edges pass the same owners, the compiler selects the scalar arguments and compiles the continuation once. [Worked example](realization/branching.md#passing-arguments-to-a-common-continuation)

Whitespace and Go-style comments are allowed. Resources have distinct names within a program. A declared resource is initial authority supplied by the caller; declaration does not allocate a buffer or open a descriptor. A session declaration describes the caller's initial local endpoint state.

```text
resource buffer payload;
session !Bool.?Unit.end;
send true;
recv Unit;
close;
release payload;
return true;
```

`send` and `recv` consume the matching session frontier. An unbound `recv` discards its value. `recv Bool as reply` gives the received value an immutable name for later sends, conditions and returns. Both arms of a conditional must return the same type and leave the same resource and session obligations, even when the condition is constant. `close` requires `end` and removes the session. `release` consumes one named resource. Returning leaves outstanding resource and session obligations in the residual state. The host still needs evidence that each physical loan has ended.

Use `let` to name an immutable `Unit` or `Bool` value. Boolean operators take `Bool` operands. `!` binds most tightly, followed by `==` and `!=` at the same precedence, then `&&` and finally `||`. Binary operators associate to the left. Parentheses override precedence. The checker types both operands, including a branch that short-circuits. For Booleans, `a == b` has the value of `if a then b else !b`. Swapping the two branches gives `a != b`. The compiler resolves these expressions during specialization. The [penalty referee](examples/penalty-kick/referee.koto) uses one local decision for both replies and its return.

Binding a resource moves ownership. After `let held = payload;`, only `held` can move or release that buffer. Each path must release the buffer before returning, either through `held` or through a name that takes ownership from it. `release held;` still uses the host method for `release.payload`. [Ownership and scope](realization/branching.md#source-contract) · [Working example](examples/execution/owned.koto)

When expanding either comparison, either Boolean can serve as the condition. The frontend puts the larger expression there so it appears only once. The [Lean model](examples/penalty-kick/inequality.lean) checks this rule against the surface type checker and evaluator. For a Boolean expression with `n` syntax nodes, the expanded expression has at most `3n² − 2` nodes.

The frontend rejects duplicate bindings in scope, missing authority, double release, session mismatches, premature close and use after close. The finite grammar has no loops or mutable variables. Use a [recurring role](realization/roles.md#source-forms) to carry data between turns. Neither grammar admits resource acquisition, delegation, parallel composition inside a participant or arbitrary effects. The [kernel](kernel.md) specifies the wider calculus.

## Commands

The saved [four-action exchange](examples/compiler/README.md) targets Linux/amd64. From the repository root, use Go 1.27+ and `leanprover/lean4:v4.35.0` to verify its Go file, Lean certificate and JSON record without overwriting them. For another target, [regenerate the exchange](examples/compiler/README.md#run) first.

```sh
out=$(mktemp -d)
export GOWORK=off LAKE_ARTIFACT_CACHE=true
go build -o "$out/koto" ./cmd/koto
"$out/koto" check -timeout 30m examples/compiler/exchange.koto
"$out/koto" verify -timeout 30m \
  -binding examples/compiler/host.json -host examples/compiler/exchange \
  -target examples/compiler/exchange/exchange_koto.go examples/compiler/exchange.koto
```

| Command | Checks | Output |
|---------|--------|--------|
| `koto fmt [-w \| -check] source.koto` | Frontend syntax and canonical formatting | Formatted source; explicit replacement with `-w`; no output with `-check` |
| `koto doctor [-json] [-timeout duration]` | Installed Go and pinned Lean/Lake availability | Text or JSON diagnosis |
| `koto ir [-check] -o endpoint.kir source.koto` | The image matches the local source under its fragment’s rules | Portable image and Lean companion. [In-place export](realization/endpoint-ir.md#export-and-replay) writes only the proof. `-check` reads both files. |
| `koto check [-json] [flags] source.koto` | Source typing and fragment-specific Lean checks | Text summary or a JSON report with proof identity and either the finite residual or the role’s wire layout and retained resources |
| `koto target [-check] -o endpoint.ts source.koto` | Endpoint projection to the [selected target](realization/endpoint-ir.md#project-to-a-host-driven-target) | Go, C++17, C#, TypeScript or WebAssembly and a Lean companion. `-check` compares both files. |
| `koto compile -binding host.json -host directory -o target.go [flags] source.koto` | Source typing, concrete host signatures, Go structure and Lean certificate | Go, `.proof.lean` and `.json` files plus a text summary |
| `koto verify -binding host.json -host directory -target target.go [flags] source.koto` | Saved artifacts against current inputs, Go, and Lean | Text summary |
| `koto link -protocol -role name -o endpoint.ts [-check] network.json` | The role, its peers and register allocation in the [linked protocol](realization/ports.md#portable-linked-endpoints) | Go, C++, C#, TypeScript or WebAssembly and a Lean companion |
| `koto link -protocol -role name -transport provider [-package name] -o main.go [-check] network.json` | Linked actions, peer names, operands and record capacity for a [native role](realization/ports.md#compile-a-linked-role) | Go command or [importable service](realization/ports.md#run-a-role-inside-a-go-service) and a Lean companion. `-check` compares both files. |
| `koto trace -events trace.json [flags] source.koto` | Reported execution prefix and exact source/loan residuals with Lean | JSON report |
| `koto help [command]` | Command lookup | Usage and flags |

Run `koto help` for an overview or `koto help compile` for one command. The flags `-h` and `--help` also work after a command. Help requires neither a source file nor Lean. Successful commands write to standard output. Errors go to standard error and set exit status 1.

Put flags before the input. `ir`, `check`, `target`, `compile`, `verify` and `trace` accept source, a saved `.kir` image or `-` for standard input. `trace` requires a finite endpoint. Both `compile` and `verify` require `-binding` and `-host`. Supply the Go file with `-o` for `compile` and `-target` for `verify`.

The default `-timeout` for these commands is two minutes. Allow extra time for the first Lean build. The timer covers Go and Lean subprocesses. For `ir`, `check`, `compile`, `verify` and `trace`, Koto reads the input and parses any recurring role before starting the timer. In-process work such as Go type checking can continue past the deadline. Each subprocess allows up to one additional second for captured pipes to close. [Timeout behavior](tooling.md#timeouts) · [Report formats](tooling.md#machine-readable-results)

### Host Selection

The compiler requires an existing host package; `-o` or `-target` must name a non-test Go file directly in that package, admitted by the selected Go command's build environment, including settings in `GOENV` and build tags in `GOFLAGS`. Caller overlays must leave the output path unmapped so that publishing the generated file affects subsequent builds. Dependency selection follows Go's automatic vendor/readonly mode or an explicit `-mod=vendor` or `-mod=readonly` in `GOFLAGS`. An explicit `-mod=mod` is checked as readonly, so validation does not enable module updates. Host dependencies must already be available, including in a selected vendor tree. Cgo host source and promoted or interface host methods are outside this binding fragment.

### Compilation and Verification

`check` runs both the frontend check and a fresh Lean check. `compile` also checks the generated Go and compiles the prospective host package through a temporary Go overlay. This replaces stale output for checking and preserves any caller overlay configured in `GOFLAGS`. Package or dependency build errors, including module-language violations and missing embedded files, reject compilation. Concrete method checking uses those same selected source contents, module language version, target sizes, and dependency exports. All validation finishes before output is replaced. Filesystem failures during replacement are reported; the three output files are not a transactional filesystem update. Exhausted time or Lean proof budgets mean validation did not finish, not that no valid realization exists.

`verify` checks the saved artifacts against the current input, binding, host and proof library. For a finite protocol it regenerates the canonical Go, certificate and evidence, then compares all three files byte for byte. For sequences and branching graphs it recognizes the control structure and actions in the saved Go and checks the certificate against the recovered program.

Verification checks host signatures, target environment, residual obligations, claims and assumptions against the evidence record. Unknown JSON fields and trailing objects are rejected. Koto runs fresh host and Lean checks using the expected certificate. It never runs arbitrary edits to a saved certificate. Verification leaves the files untouched.

Use the [standalone acceptance command](validation.md) to check the whole distribution, including regression cases for altered artifacts.

### Trace Checking

`trace` accepts finite sequences, branches and [protocols](realization/ports.md#ownership-and-composition). Branching traces carry successful bound Bool receive values and check the selected path together with resource loans.

`trace` couples source execution with the request-lifetime ledger. It checks reported action attempts, admissions, results, cancellation, and completions, then validates the exact final state in Lean. Its JSON report distinguishes source completion from outstanding host loans. An optional input budget also checks [conditional polling bounds](realization/progress.md). See the [trace format and capture assumptions](realization/execution.md); the command does not capture or run a concrete host.

## Diagnostics

Source errors identify the file, line, and column. A mismatched action names the expected session frontier. For example, `send ();` on line 2 of a program with session `!Bool.end` produces:

```text
koto: example.koto:2:1: send Unit does not match session frontier: expected send Bool
```

An undefined return value points to the name itself. `return missing;` on line 2 produces:

```text
koto: example.koto:2:8: unbound value "missing"
```

The checker also resolves names in nested branches and branches excluded by a constant condition. A finite endpoint can use a value from a preceding `recv … as`, a local `let` or a typed tuple parameter in scope. Bindings introduced inside one arm are private to that arm.

An unknown action points to its first character. Missing syntax at the end of a file names the missing token or terminal form. Invalid flags and missing compile options are reported before source files or proof tooling are accessed. Trace diagnostics identify the events file; replay errors include the event index. A blocked release also identifies its source location and the live request's token and generation.

Common diagnostics and next steps:

| Diagnostic | Next step |
|------------|-----------|
| `required toolchain ... is not installed` | Use an environment with the exact version in [lean-toolchain](lean-toolchain). |
| `host build ...` or `host typing: ...` | Fix the reported Go error; check bound methods against the [host signatures](#concrete-host-contract). |
| `output filename is excluded by the active Go build environment` | Choose a filename admitted by the selected GOOS, GOARCH, and build tags. Files beginning with `_` or `.` are excluded. |
| `saved Go target ... differs from current target ...` | Run `go env GOOS GOARCH` in the host directory. Restore the original target to verify the saved evidence, or recompile for the new target. |
| `evidence mismatch: ...` or `certificate does not match ...` | Review the changed inputs, regenerate all three artifacts with `compile`, then rerun `verify`. |
| `release ... blocked by live request ...` | Inspect that full request key. The captured execution must show every borrower's actual terminal event before successful release; see the [trace contract](realization/execution.md#capture-and-trust-boundary). |

## Concrete Host Contract

The [example binding](examples/compiler/host.json) names a package, generated machine, concrete host type, and exactly the methods used by the program:

```json
{
  "package": "exchange",
  "machine": "Exchange",
  "host": "Host",
  "methods": {
    "send.bool": "SendBool",
    "recv.unit": "ReceiveUnit",
    "close": "CloseSession",
    "release.payload": "ReleasePayload"
  }
}
```

| Binding key | Method signature on the concrete host |
|-------------|--------------------------------------|
| `send.bool` | `(bool) (uint64, error)` |
| `send.unit` | `() (uint64, error)` |
| `recv.bool` | `() (bool, uint64, error)` |
| `recv.unit` | `() (uint64, error)` |
| `close` | `() (uint64, error)` |
| `release.<resource-name>` | `() (uint64, error)` |

Each action contract names a distinct method on the concrete host. If the host package defines an unexported method named `close`, the binding `"close": "close"` lets the generated machine call it as `host.close()`. Inside that method, Go's built-in `close(ch)` still closes a channel. [Go method declarations](https://go.dev/ref/spec#Method_declarations)

A generic method can implement an action when Go infers the required signature at every call in the generated endpoint. For example, if the host declares `Vote[T ~bool](value T) (uint64, error)`, the call `host.Vote(true)` selects `bool` and satisfies `send.bool`. The host can use the same method with a named `Ballot` type elsewhere. The compilation record stores the signature selected by the endpoint. [Go type inference](https://go.dev/ref/spec#Type_inference)

The checker rejects wrong signatures, promoted methods, interface hosts, and package-level declarations that shadow predeclared names used by the machine. The package clause introduces no binding, so a host in `package bool` can use `bool` as its vote type. [Go declarations and scope](https://go.dev/ref/spec#Declarations_and_scope)

Go type-checks each method body. The endpoint proof assumes that each method implements the action contract below.

Each method attempts its declared action. A `nil` error witnesses exactly one logical commitment. A non-nil error retains that action and its logical frontiers, while preserving the exact progress/error observation. Such a call may have made physical progress: the host must track it and resume without duplicating already-performed work. A terminal or ownership-changing failure needs a richer contract and cannot be bound to this noncommitting fragment. The caller may stop polling after an error; no retry or liveness policy is imposed.

For `urex`, keep request identities, operation generations, outstanding buffer loans, and completion state inside the host. A release method may report success only when its resource-retirement contract is satisfied. A session close does not imply descriptor retirement; local send completion does not imply remote application commitment. Follow the [proactor](realization/proactor.md) and [network](realization/network.md) contracts when constructing such adapters. This compiler does not ship a proved `urex`, HTTP/2, WebSocket, or QUIC adapter. The [lifetime ledger](realization/lifetime.md) supplies a checked retirement obligation, connected to source execution by the [trace checker](realization/execution.md). The current frontend does not synthesize or establish completeness of an adapter's physical loan inventory.

## Generated Execution

The zero value of the generated machine starts one execution:

```go
var machine Exchange
var host Host
progress, result, done, err := machine.Step(&host)
```

For `Unit` results, `Step` returns `(progress uint64, done bool, err error)`. For `Bool`, it returns `(progress uint64, result bool, done bool, err error)`. Every poll attempts at most one action. Interpret its result as follows:

| `err` | `done` | Meaning |
|-------|--------|---------|
| Non-nil | `false` | The current action remains pending; the program position is unchanged. Physical progress may already have occurred. |
| `nil` | `false` | One action committed. The next poll continues at the successor instruction, which may start another turn. |
| `nil` | `true` | The source program is complete and its result is valid. Residual resource/session obligations still apply. |

`progress` is the exact value returned by the host for that poll. The machine does not accumulate it. A Boolean `result` is a placeholder until `done` is true. The last successful action on a terminating path returns that path’s result. A finite endpoint with no actions still declares a session and a return value. It completes on its first poll. Subsequent terminal polls return zero progress and the same result with `done=true` and `err=nil`, without calling the host.

The [sequencing example](examples/compiler/README.md) commits four actions in four successful polls. Only the fourth reports `done=true`. The [branching example](examples/branching/README.md) remembers a received Boolean in the program counter and returns the selected value.

A [recurring role](realization/roles.md#contract) uses the `Unit` signature. At `become`, the final transfer of the turn selects the next entry and leaves `done=false`. The host keeps the same machine and resources. Only a terminal arm closes the session, releases the resources and returns `()`.

The caller must use one owner, avoid copying a live machine or polling it concurrently, and retain the same host/resource identities across polls. Go does not enforce these affine obligations. Remaining resources stay with the host/caller after completion. There is no automatic cleanup or cancellation.

Execution contains a program counter and direct concrete method calls. There is no Koto interpreter, runtime syntax tree, closure, interface dispatcher, or duplicate result store. The host and selected protocol retain all necessary state. Development-time parsing, checking, certificates, and process management may allocate; they are absent from generated execution.

## Evidence and Trust Boundary

For output `plan.go`, `koto compile` writes the following files.

| Artifact | Meaning |
|----------|---------|
| `plan.go` | Generated concrete Go state machine |
| `plan.go.proof.lean` | Checked program, target correspondence and theorems for the selected fragment |
| `plan.go.json` | Source/binding/target/proof-input hashes, checked host-file hashes and signatures, GOOS/GOARCH, residual obligations, checked claims, and assumptions |

`host_typing.source_sha256` identifies the selected host Go sources. `host_typing.embedded_sha256` identifies the external files that Go selects for `//go:embed` in that package. Both use package-relative names and the bytes selected by the active overlay. Recompile hosts with embedded data to add these hashes to older reports.

When a selected file is one of the three compiler outputs, `host_typing.embedded_outputs` records its logical name and its role as target, certificate or report. Go resolves patterns against the prospective outputs and the caller's overlays, including on a first build. Verification checks target and certificate bytes and compares an embedded report with its canonical JSON. Assembly, transitive dependencies, host behavior and final executable linking retain their separate trust boundaries.

Every compilation builds an embedded, self-contained copy of the proof library in a fresh temporary directory. It runs the whole-library transitive axiom audit, then checks the certificate. It uses no existing project proof cache. For `F_seq`, Lean proves that the encoded source checks to the recorded residual, its lowering equals the actions recovered from actual Go call sites, and every admitted machine run preserves the source obligations.

The fourth theorem gives the recovered target's [conditional polling bound](realization/progress.md) for any supplied noncommit limit and admitted run satisfying it. It does not assert that the concrete host meets that limit.

For `F_branch` source, evidence uses `koto/F_branch/3`. Its certificate checks all-arm named-source admission, specialization, tree typing, the recovered graph, same-reply tree and surface executions, residual preservation and exact return semantics. It also derives a conditional polling bound using maximum path length. Lean checks the proposed tree against a separate source encoding and checks the graph relation independently of the Go emitter. Parsing and direct source encoding remain trusted frontend steps. [Surface theorems](realization/specialization.md#checked-connection) · [Graph theorems](realization/branching.md#control-graph-and-proofs)

Compiling a [sequence or branching graph](realization/endpoint-ir.md#compile-trace-and-link) produces `koto/ir-go/1`, even for an image exported from a straight-line sequence. Koto also checks that the recovered Go graph matches the supplied addresses and that every instruction is reachable. Use the same image with `verify`. The source digest covers the entire input file.

For a [finite protocol](realization/ports.md#go-and-client-execution), both source and image produce `koto/protocol-go/1`. The [Go reader](internal/gogen/port_recognize.go) checks the control flow of `Step` and recovers the expressions passed to the host and returned to the caller. Lean checks those expressions against the normalized program under the certified register allocation. It also compares the exact Go and input bytes with the certificate. This relies on source elaboration, the Go syntax reader and their encodings.

For a [recurring role](realization/roles.md), evidence uses `koto/role-go/1`. Each graph entry identifies a state and its data. The certificate checks the normalized body against the recovered graph, including both replies and the invariant at each reachable entry. The report's terminal residual is empty because exit requires close and release. During recurrence the resources remain with the running role. Inspect `koto check -json` for those bindings and the public wire schema.

The trusted correspondence includes the source parser and Lean encoding, fragment-specific Go emitter or recognizer, Go type checker/compiler, host contract, and caller ownership discipline. The recognizer itself remains unmechanized. Hashes identify inputs; they are not signatures or proof of an unchanged future host. Recompile after changing any source, binding, host, compiler, or proof library. Editing output invalidates its evidence.

The proved cost is additive logical action cost for the flat lowering. [Example measurements](examples/compiler/README.md) compare the same polling plan on the same toolchain. Neither establishes general physical cost preservation, kernel retirement, network conformance, or deadlines.
