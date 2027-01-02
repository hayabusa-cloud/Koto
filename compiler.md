# Koto Compiler

An endpoint describes one participant’s next action and what it still owns. Choose how the generated code will interact with its host.

| Starting point | Command | Who drives I/O? |
| --- | --- | --- |
| A client or server event loop | [`koto compile`](realization/endpoint-ir.md#project-to-a-host-driven-target) without a Go binding | The host reads the next action, performs it and reports the result. |
| A Go host with concrete methods | [`koto compile`](#concrete-host-contract) | The host calls `Step`, which invokes the bound methods directly. |
| A group of named `protocol` endpoints | [`koto link -protocol -role`](realization/ports.md#compile-a-linked-role) | The host drives a portable endpoint, or a generated Go worker runs on `urex` with the selected transport. |

`koto check dungeon.koto` checks a local program. `koto compile dungeon.koto` runs the checks and generates Go. For a [request/reply service](realization/roles.md#check-a-service), both commands check the authored laws on every state and input. Use [`koto ir`](realization/endpoint-ir.md#export-and-replay) to save the instruction graph and its Lean companion for independent replay.

For example, the [dungeon gate](examples/framed/gate/gate.koto) receives one record and sends one Boolean per visit. Its [Go binding](examples/framed/gate/host.json) needs just two methods. The generated `Step` calls `ReceiveBool` once per field, then `SendBool` for the reply. If the send blocks, the next call to `Step` retries the reply without rereading the visit. [Inspect the host and run the example](examples/framed/README.md#carry-a-key-between-visits)

When a participant needs to distinguish two peers sending the same kind of message, give `koto link -protocol -role` the [lineup](realization/ports.md#portable-linked-endpoints). The generated endpoint can then check which peer and exchange the host reports. The host still has to identify the connection that delivered the message. See [code generation commands](tooling.md#generate-code) and [replay commands](tooling.md#replay-and-hand-off-work).

The compiler supports [finite sequencing](correspondence.md) (`F_seq`), [received values and conditionals](realization/branching.md) (`F_branch`), [finite protocols](realization/ports.md) with structured messages and delegation, and [recurring roles](realization/roles.md) for stateful sessions. The tools use the Go standard library and the pinned Lean toolchain.

## Source Language

Use the following grammar for sequencing and branching. A file starting with `protocol` uses [ordered sums and products](realization/ports.md#one-decision-per-message) and commits a whole message in one action. A file starting with `role` uses the [recurring grammar](realization/roles.md#source-forms). It adds nominal enums, records, pure functions, named states, invariants and checked recurrence. Host bindings see the individual bits of a message.

```text
program  ::= resource* "session" session ";" body host?
host     ::= "go" "{" go_declarations "}"
body     ::= action* ("return" (value | control) ";"
           | "let" identifier "=" control ";" body
           | "if" value "{" body "}" "else" "{" body "}"
           | "let" "(" params ")" "=" "if" value edge "else" edge ";" body)
control  ::= "reset" "{" body "}"
           | "shift" identifier "{" body "}"
           | "resume" identifier "(" value ")"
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

### Delimited control

Use [`reset`, `shift` and `resume`](realization/branching.md#control-a-saved-computation) in a finite `session` endpoint when a local rule needs to use the answer of the code that follows it. A control expression can supply a `let` binding or a `return`. In a control block, `if test { return value; }` followed by another body uses that body as the false arm.

`reset` marks the end of the saved code. `shift k` gives its clause one local name for the code up to that boundary. A clause may call `resume k(value)` once along each path. To return early, it must be safe to skip every path through the saved code. In particular, a pending receive, send or close requires resumption. Keep ownership moves and releases outside the reset. The compiler checks both arms before selecting a branch.

## Commands

The saved [four-action exchange](examples/compiler/README.md) targets Linux/amd64. From the repository root, use Go 1.27+ and `leanprover/lean4:v4.35.0` to verify its Go file, Lean certificate and JSON record without overwriting them. For another target, [regenerate the exchange](examples/compiler/README.md#run) first.

```sh
out=$(mktemp -d)
export GOWORK=off LAKE_ARTIFACT_CACHE=true
go build -o "$out/koto" ./cmd/koto
"$out/koto" check -timeout 30m examples/compiler/exchange.koto
"$out/koto" check -timeout 30m \
  -binding examples/compiler/host.json -host examples/compiler/exchange \
  -target examples/compiler/exchange/exchange_koto.go examples/compiler/exchange.koto
```

| Command | Checks | Output |
|---------|--------|--------|
| `koto fmt [-w \| -check] source.koto` | Frontend syntax and canonical formatting | Formatted source; explicit replacement with `-w`; no output with `-check` |
| `koto doctor [-json] [-timeout duration]` | Installed Go and pinned Lean/Lake availability | Text or JSON diagnosis |
| `koto ir [-compact] [-check] -o endpoint.kir source.koto` | The image matches the local source under its fragment’s rules | Portable image and Lean companion. Use [`-compact`](realization/roles.md#share-recurring-addresses) to share recurring addresses. [In-place export](realization/endpoint-ir.md#export-and-replay) writes only the proof. `-check` reads both files. |
| `koto check [-json] [flags] source.koto` | Source typing and fragment-specific Lean checks | Text summary or a JSON report with proof identity and either the finite residual or the role’s wire layout and retained resources |
| `koto check -against reference.koto revised.koto` | Initial state, nominal types and all laws of the [reference service](realization/roles.md#change-an-implementation) | Text summary or JSON with the reference digest |
| `koto compile -against reference.koto revised.koto` | The revised graph satisfies the reference laws | Generated code and proof. Pass the same `-against` to `check -target`. |
| `koto compile [-target ts] source.koto` | Checked endpoint code with a Lean certificate | Defaults to Go. The selected target determines the extension. |
| `koto check -target source_koto.ts source.koto` | Generated code and proof against the current source | Checks both files without rewriting them |
| `koto compile -portable -o endpoint.go source.koto` | [Go endpoint](realization/endpoint-ir.md#project-to-a-host-driven-target) driven by the caller even when the source includes a Go block | Go and a Lean companion. Pass `-portable` again to `check -target`. |
| `koto compile -binding host.json -host directory -o target.go [flags] source.koto` | Source typing, concrete host signatures, Go structure and Lean certificate | Go, `.proof.lean` and `.json` files plus a text summary |
| `koto check -binding host.json -host directory -target target.go [flags] source.koto` | Saved artifacts against current inputs, Go, and Lean | Text summary |
| `koto link -protocol -role name -o endpoint.ts [-check] network.json` | The role, its peers and register allocation in the [linked protocol](realization/ports.md#portable-linked-endpoints) | Go, C++, C#, TypeScript or WebAssembly and a Lean companion |
| `koto link -protocol -role name -transport provider [-package name] -o main.go [-check] network.json` | Linked actions, peer names, operands and record capacity for a [native role](realization/ports.md#compile-a-linked-role) | Go command or [importable service](realization/ports.md#run-a-role-inside-a-go-service) and a Lean companion. `-check` compares both files. |
| `koto link -repeat -role name -transport provider -package name [-record-bytes n] -o role.go [-check] room.json` | Both sources and their routes in a [recurring Boolean exchange](realization/roles.md#compile-a-recurring-exchange) | Go service with a resident owner and a Lean companion |
| `koto trace -events trace.json [flags] source.koto` | Reported execution prefix and exact source/loan residuals with Lean | JSON report |
| `koto help [command]` | Command lookup | Usage and flags |

Run `koto help` for an overview or `koto help compile` for one command. The flags `-h` and `--help` also work after a command. Help requires neither a source file nor Lean. Successful commands write to standard output. Errors go to standard error and set exit status 1.

Put flags before the input. `ir`, `check`, `compile` and `trace` accept source, a saved `.kir` image or `-` for standard input. `trace` checks a finite recording, which may span multiple turns. To choose an output file or read from standard input, pass `-o` to `compile`. To recheck that file and its evidence, pass its path to `check -target`. See [target selection](tooling.md#generate-code).

Commands that check proofs default to `-timeout 30m` to allow for the first Lean build. Go and Lean subprocesses share that deadline. For `ir`, `check`, `compile` and `trace`, Koto reads the input before starting the timer. In-process work such as Go type checking can continue past the deadline. Each subprocess allows up to one additional second for captured pipes to close. [Timeout behavior](tooling.md#timeouts) · [Report formats](tooling.md#machine-readable-results)

### Host Selection

Use an existing Go package or supply the whole host in a [Go block](#embedding-go). In either case, `-o` or `-target` must name a non-test Go file directly in that package, admitted by the selected Go command's build environment, including settings in `GOENV` and build tags in `GOFLAGS`. Caller overlays must leave the output path unmapped so that publishing the generated file affects subsequent builds. Dependency selection follows Go's automatic vendor/readonly mode or an explicit `-mod=vendor` or `-mod=readonly` in `GOFLAGS`. An explicit `-mod=mod` is checked as readonly, so validation does not enable module updates. Host dependencies must already be available, including in a selected vendor tree. Cgo host source and promoted or interface host methods are outside this binding fragment.

Go opens a relative `-overlay` path from the host directory and follows symbolic links along the way. Inside the file, Go cleans the paths in `Replace` relative to that same directory.

If a server and a replay package share a generated endpoint, both hosts must implement any new send method it calls. Before publishing the file, Koto checks both packages against the proposed code. This also covers a symbolic link to the file or its directory, even on the first build. An explicit overlay for the dependency still controls which files it sees.

Keep the overlay file and the host’s Go sources separate from the generated target, proof and verification record. Koto follows symbolic links and overlay mappings when checking for collisions. This protects test files and sources excluded by build constraints, even though they do not contribute to the host’s type check. You can still [embed a generated file](#evidence-and-trust-boundary) as data.

### Compilation and Verification

Use `koto check` to check the input with the frontend and Lean. When you compile for a Go host, Koto also builds the package with the proposed Go file in place of any previous output. A temporary overlay preserves the rest of the host’s build configuration, including overlays in `GOFLAGS`. Koto checks concrete methods against the same source files, module language version, target sizes and dependency exports.

A build error, such as a missing embedded file or a feature outside the module’s Go version, leaves the previous output in place. A filesystem error while writing the files can leave a partial build. If the time or proof budget runs out, the result remains unknown.

Use `koto check -target` to verify an existing build without changing it. Koto checks the host signatures, target environment, residual obligations, claims and assumptions against the [evidence record](#evidence-and-trust-boundary). It rejects unknown JSON fields and trailing objects.

- For a finite protocol, Koto compares the saved Go file, certificate and report byte for byte with the files it would generate. A mismatch stops the check before proof replay.
- For sequences and branching graphs, Koto reads the control flow and actions from the saved Go file and checks the certificate against the recovered program.

In both cases, successful verification requires a fresh Lean check of the certificate Koto derives from the current inputs. Koto never runs edits to the saved certificate.

Use the [standalone acceptance command](validation.md) to check the whole distribution, including regression cases for altered artifacts.

### Trace Checking

`trace` accepts sequences, branches, [protocols](realization/ports.md#ownership-and-composition) and [recurring roles](realization/execution.md#recurring-roles). Branching traces carry successful bound Bool receive values. A role trace keeps the same loan ledger as it follows those decisions from turn to turn.

`trace` couples source execution with the request-lifetime ledger. It checks reported action attempts, admissions, results, cancellation, and completions, then validates the exact final state in Lean. Its JSON report distinguishes source completion from outstanding host loans. An optional input budget also checks [conditional polling bounds](realization/progress.md). See the [trace format and capture assumptions](realization/execution.md); the command does not capture or run a concrete host.

## Diagnostics

Source errors identify the file, line, and column. In Koto source, including embedded Go, columns start at 1 and count Unicode code points. A tab counts as one character.

A mismatched action names the expected session frontier. For example, `send ();` on line 2 of a program with session `!Bool.end` produces:

```text
koto: example.koto:2:1: send Unit does not match session frontier: expected send Bool
```

An undefined return value points to the name itself. `return missing;` on line 2 produces:

```text
koto: example.koto:2:8: unbound value "missing"
```

The checker also resolves names in nested branches and branches excluded by a constant condition. A finite endpoint can use a value from a preceding `recv … as`, a local `let` or a typed tuple parameter in scope. Bindings introduced inside one arm are private to that arm.

For an [embedded Go block](#embedding-go), `compile` and `check -target` trace Go build errors back to the original tokens when possible. A missing import points to the package path or its alias. If a `//go:embed` directive lists several patterns, the diagnostic points to the one that failed. If two methods have the same name on the same receiver type, Koto identifies both declarations.

A location such as `player.kir (embedded source):10:14` refers to line 10 of the source stored in the image. Edit the corresponding `.koto` file and rebuild the image.

A location labeled `generated player.go` refers to the proposed output. If the Go compiler flags several uses of a method’s result in the same action, Koto shows the required signature once. For example, if `Receive` returns progress as `int`, look for `recv.bool requires host.Receive with signature func() (bool, uint64, error)`. Correct the method or its binding. A failed build leaves the previous output in place.

An unknown action points to its first character. Missing syntax at the end of a file names the missing token or terminal form. Invalid flags and missing compile options are reported before source files or proof tooling are accessed. Trace diagnostics identify the events file; replay errors include the event index. A blocked release also identifies its source location and the live request's token and generation.

For example, a host might embed every file in `maps/*.json`. If `maps/spawn.json` changes, the Go code can still compile. When you verify the saved build, Koto identifies the changed input by its path in the package.

```text
koto: evidence mismatch: host_typing.embedded_sha256["maps/spawn.json"] differs
  Restore the recorded inputs or recompile if the change was intentional
```

Check the file and any active Go overlay. If several entries in a field differ, Koto names the first in lexical order. An entry that appears only in the saved report or only in the current build can also indicate a change in the files selected by Go.

The following diagnostics point to other common causes.

| Diagnostic | Next step |
|------------|-----------|
| `required toolchain ... is not installed` | Use an environment with the exact version in [lean-toolchain](lean-toolchain). |
| `host build ...` or `host typing: ...` | Fix the reported Go error; check bound methods against the [host signatures](#concrete-host-contract). |
| `Go ignores ... because the filename starts with ...` | Use `player.go` instead of `_player.go` or `.player.go`. Go skips both names even when you supply the file explicitly. |
| `Go rejects ... because the filename starts with ...` | Start the filename with a letter or digit. A file named `@player.go` prevents Go from building the package. The same code can build as `player@demo.go`. |
| `Go ignores files in package "documentation"` | Choose a different package name for the [linked role](tooling.md#compile-a-linked-role), such as `-package player`. |
| `TypeScript treats ... as a declaration file` | [Generate the implementation](tooling.md#generate-code) with `-o player.ts`. TypeScript reserves names containing `.d.` for declarations. |
| `output filename is excluded by the active Go build environment` | Choose a filename admitted by the selected GOOS, GOARCH, and build tags. |
| `saved Go target ... differs from current target ...` | Run `go env GOOS GOARCH` in the host directory. Restore the original target to verify the saved evidence, or recompile for the new target. |
| `Lean toolchain changed` or `proof inputs changed` | Compare `koto doctor -json` with `proof.toolchain` and `proof.inputs_sha256` in the saved Go record. Use the intended compiler to [regenerate all three artifacts](validation.md#refresh-a-saved-go-example), then rerun `check -target`. |
| `certificate digest changed` or `certificate does not match ...` | Check that the Go file, Lean certificate and JSON record came from the same compilation. Regenerate them together and rerun `check -target`. |
| Other `evidence mismatch` errors | Compare the named field with the saved report. Restore the inputs for that build or regenerate the artifacts together. |
| `release ... blocked by live request ...` | Inspect that full request key. The captured execution must show every borrower's actual terminal event before successful release; see the [trace contract](realization/execution.md#capture-and-trust-boundary). |

## Concrete Host Contract

Run `koto check -json` before writing a host. The [report](tooling.md#reading-a-check-report) lists each action key once in `required_bindings` and gives its Go function type in `go_signatures`. You choose the method names.

Koto derives the report and the generated Go calls from the same checked actions. For example, the [voting table](examples/lobby/table/role.koto) moves `ballot` to `pending` and later executes `release pending`. The [host binding](examples/lobby/table/host.json) uses `release.ballot` because the move gives the same buffer a new local name. All three sends share `send.bool`.

The [example binding](examples/compiler/host.json) names the package, generated machine, concrete host type and methods for the [exchange](examples/compiler/exchange.koto). Put all actions in one `methods` object. Koto rejects a second `methods` field even if spelled `Methods`. Action keys inside the object are case-sensitive.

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

Finite sequences, branches and recurring roles use the following signatures. A [`protocol`](realization/ports.md#ownership-and-composition) passes every message as a `uint32` rank, including `Bool` and `Unit`.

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

### Embedding Go

Suppose a player sends the command `ready`. The server has the command as text, and the endpoint expects a Boolean. In `player.koto`, put the Go method that converts the command next to the endpoint that reads it.

```text
session ?Bool.end;
recv Bool as ready;
close;
return ready;

go {
  type Host struct{ Command string }

  func (h *Host) Receive() (bool, uint64, error) {
    return h.Command == "ready", 1, nil
  }

  func (*Host) Close() (uint64, error) { return 0, nil }
}
```

The endpoint requests a Boolean with `recv Bool`. The binding tells Koto to call `Host.Receive` for that request and `Host.Close` at the end of the session. This host reads a field in memory, so closing the session requires no I/O. Save the binding as `host.json` in the same directory.

```json
{
  "package": "room",
  "machine": "Player",
  "host": "Host",
  "methods": {"recv.bool": "Receive", "close": "Close"}
}
```

With these two files in a new directory, build the `room` package and verify the generated code. Use `GOWORK=off` for all three host operations so Koto and Go both use the new module even inside an existing workspace.

```sh
go mod init example.org/room
koto fmt -w player.koto
koto ir -o player.kir player.koto
GOWORK=off koto compile -binding host.json -host . -o player.go player.kir
GOWORK=off koto check -binding host.json -host . -target player.go player.kir
GOWORK=off go build .
```

In `player.go`, the first call to `Player.Step` reads the command. The second closes the session and returns the decision. With `&Host{Command: "ready"}`, the result is `true`. Any other command yields `false`.

A finite endpoint, a `role` or a `protocol` may end with one `go { ... }` block. Write Go imports and top-level declarations inside it. The binding supplies the package name. Only whitespace and comments may follow the block.

The generated file contains the declarations followed by the machine. You can keep shared types and methods in other files in the package. For example, the [gate](examples/framed/gate/gate.koto) takes one eligibility snapshot per visit, while the [sender](examples/framed/gate/host.go) manages the lifetime of a frame on `urex`.

The only connection to Koto values is the [action contract](#concrete-host-contract). A Go local cannot read a Koto variable by name. The machine calls the bound method directly, so adding a block needs no interpreter or extra dispatch. Keep the same host across retries. Host code must preserve ownership, avoid reentering the machine and implement the commitment rules above.

`check` parses the block and checks the endpoint. Host-bound `compile` and `check -target` also build the selected package and check the concrete method signatures. The Lean proof covers the endpoint under the host contract. Review the Go bodies as you would any other code in your service.

The portable image retains the complete source, including the block. Proofs that record source bytes can contain it too. Keep server-only implementation details in separate Go files if you distribute these artifacts. Only a host-bound Go build includes the block in generated code. Use `koto compile -portable -o client.go player.koto` for a Go endpoint driven by the caller and `koto check -portable -target client.go player.koto` to recheck it.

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
| `plan.go` | Generated concrete Go state machine and any authored Go block |
| `plan.go.proof.lean` | Checked program, target correspondence and theorems for the selected fragment |
| `plan.go.json` | Source/binding/target/proof-input hashes, checked host-file hashes and signatures, GOOS/GOARCH, residual obligations, checked claims, and assumptions |

When present, `host_typing.go_block_sha256` identifies the formatted declarations from the Go block. `host_typing.source_sha256` identifies the other selected host Go sources. `host_typing.embedded_sha256` identifies the external files that Go selects for `//go:embed` in that package. Both use package-relative names and the bytes selected by the active overlay. Recompile hosts with embedded data to add these hashes to older reports.

Go resolves embed patterns against the prospective outputs and the caller's overlays, including on a first build. Koto keeps its temporary files out of recursive directory matches. For a glob such as `assets/*`, keep `TMPDIR` and `GOTMPDIR` outside `assets` to avoid matching a temporary build directory directly.

When a selected file is one of the three compiler outputs, `host_typing.embedded_outputs` records its logical name and its role as target, certificate or report. For example, if a Go overlay maps `assets/plan.json` to `plan.go.json`, Koto records `assets/plan.json` as the report even before the first build. A symbolic link that Go accepts follows the replacement file. A separate hard link retains the old bytes. Verification checks target and certificate bytes and compares an embedded report with its canonical JSON.

Assembly, transitive dependencies, host behavior and final executable linking retain their separate trust boundaries.

Each compilation builds the embedded proof library in a fresh temporary directory, independently of the checkout’s `.lake` directory. Lake can reuse compiled modules from its local artifact cache. Koto still runs the whole-library transitive axiom audit and checks the certificate for this compilation. For `F_seq`, Lean proves that the encoded source checks to the recorded residual, its lowering equals the actions recovered from actual Go call sites, and every admitted machine run preserves the source obligations.

The fourth theorem gives the recovered target's [conditional polling bound](realization/progress.md) for any supplied noncommit limit and admitted run satisfying it. It does not assert that the concrete host meets that limit.

For `F_branch` source, evidence uses `koto/F_branch/3`. Its certificate checks all-arm named-source admission, specialization, tree typing, the recovered graph, same-reply tree and surface executions, residual preservation and exact return semantics. It also derives a conditional polling bound using maximum path length. Lean checks the proposed tree against a separate source encoding and checks the graph relation independently of the Go emitter. The [finite reader](Proof/FiniteText.lean) reconstructs the named program from the original source, including the unselected arms. [Surface theorems](realization/specialization.md#checked-connection) · [Graph theorems](realization/branching.md#control-graph-and-proofs)

Compiling a [sequence or branching graph](realization/endpoint-ir.md#compile-trace-and-link) produces `koto/ir-go/1`, even for an image exported from a straight-line sequence. Koto also checks that the recovered Go graph matches the supplied addresses and that every instruction is reachable. Use the same image with `check -target`. The source digest covers the entire input file.

For a [finite protocol](realization/ports.md#go-and-client-execution), both source and image produce `koto/protocol-go/1`. The [Go reader](internal/gogen/port_recognize.go) checks the control flow of `Step` and recovers the expressions passed to the host and returned to the caller. Lean checks those expressions against the normalized program under the certified register allocation. It also compares the exact Go and input bytes with the certificate. This relies on source elaboration, the Go syntax reader and their encodings.

For a [recurring role](realization/roles.md), evidence uses `koto/role-go/1`. Each reachable state and argument tuple has an entry in the certificate. Several entries may share an address in a compact image. The certificate checks the normalized body against the recovered graph, including both replies and the invariant at each reachable entry. The report's terminal residual is empty because exit requires close and release. During recurrence the resources remain with the running role. Inspect `koto check -json` for those bindings and the public wire schema.

For finite endpoints and recurring roles, a second [Go printer](Proof/EndpointGo.lean) reads the supplied binding and resolves each method from its action and the original resource names. It compares the complete generated file, including the formatted declarations of any embedded Go block. To check the included exchange independently, run the saved certificate with the matching Lean library.

```sh
lake build Proof
dir=examples/compiler
file=$dir/exchange/exchange_koto.go
lake env lean --run "$file.proof.lean" --check "$dir/exchange.koto" "$dir/host.json" "$file"
koto check -binding "$dir/host.json" -host "$dir/exchange" -target "$file" "$dir/exchange.koto"
```

Lean compares the original source, binding and emitted bytes. For an installed graph, insert its `.kir` path after the source to check its addresses too. The Koto command also rebuilds the claim from the inputs, checks the concrete host signatures and compares the saved build record. When the build used an image, supply that image to Koto.

The proof kernel checks the general theorems. The executable reader and printer comparisons use Lean's evaluator. The Go toolchain still validates identifiers, parses and formats embedded declarations, resolves imports and compiles the program. The proof assumes the target executes the specified operations and the host fulfills the call and ownership contracts. The separate finite protocol compiler retains its [schema and host assumptions](realization/ports.md). Recompile after changing the source, binding, host, compiler or proof library.

The proved cost is additive logical action cost for the flat lowering. [Example measurements](examples/compiler/README.md) compare the same polling plan on the same toolchain. Neither establishes general physical cost preservation, kernel retirement, network conformance, or deadlines.
