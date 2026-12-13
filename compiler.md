# Koto Compiler

The compiler admits `F_seq` for [finite sequencing](correspondence.md), `F_branch` for [received values and conditionals](realization/branching.md) and [recurring roles](realization/roles.md) for stateful sessions. `koto compile` emits a Go state machine, a Lean certificate, and an evidence record. The machine calls methods on a concrete host, such as a server using `code.hybscloud.com/urex`. The compiler tools themselves use the Go standard library and the pinned Lean toolchain.

`koto target` emits endpoint code for a client or server event loop. Both commands accept endpoint source or a portable graph. A graph’s Lean companion can replay the source-to-graph claim against the saved file. [Target formats and host interface](realization/endpoint-ir.md#project-to-a-host-driven-target)

## Source Language

Use the following grammar for finite endpoints. A file starting with `role` uses the [recurring grammar](realization/roles.md#source-forms). It adds nominal enums, records, pure functions, named states, invariants and checked recurrence. Host bindings see the individual bits of a message.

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
comparison  ::= unary ("!=" unary)*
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

`send` and `recv` consume the matching session frontier. An unbound `recv` discards its value; `recv Bool as reply` binds it for later sends, conditions and returns. Bindings are immutable. Both conditional arms must return the same type and leave the same resource/session obligations, even when their condition is constant. See the [branching contract](realization/branching.md) for scoping, specialization and the limits on finite graph construction. `close` requires `end` and removes the session; `release` consumes one named authority. Returning preserves every remaining resource and session obligation. A returned value is not resource-retirement evidence. The evidence record reports the exact residual state.

Use `let` to name a pure Unit or Bool value in the current scope. Boolean operators take Bool operands. From tightest to loosest, they are `!`, `!=`, `&&` and `||`. Parentheses override precedence. The checker types both operands, including a branch that short-circuits. For Booleans, `a != b` has the value of `if a then !b else b`. The compiler resolves these expressions during specialization. The [penalty referee](examples/penalty-kick/referee.koto) uses one local decision for both replies and its return.

When expanding `a != b`, either Boolean can serve as the condition. The frontend puts the larger expression there so it appears only once. The [Lean model](examples/penalty-kick/inequality.lean) checks this rule against the surface type checker and evaluator. For a Boolean expression with `n` syntax nodes, the expanded expression has at most `3n² − 2` nodes.

The frontend rejects duplicate names, missing authority, double release, session direction/type mismatches, premature close, and use after close with source locations. Loops, mutable variables, acquisition, delegation, parallelism, richer data types and arbitrary effects remain outside the executable fragments. The larger [calculus](kernel.md) is a specification, not this parser's grammar.

## Commands

Run from this repository with Go 1.27+ and `leanprover/lean4:v4.35.0` installed:

```bash
GOWORK=off go build -o /tmp/koto ./cmd/koto
/tmp/koto --help
/tmp/koto help compile
/tmp/koto check examples/compiler/exchange.koto
GOWORK=off /tmp/koto compile \
  -binding examples/compiler/host.json -host examples/compiler/exchange \
  -o examples/compiler/exchange/exchange_koto.go examples/compiler/exchange.koto
```

| Command | Checks | Output |
|---------|--------|--------|
| `koto fmt [-w \| -check] source.koto` | Frontend syntax and canonical formatting | Formatted source; explicit replacement with `-w`; no output with `-check` |
| `koto doctor [-json] [-timeout duration]` | Installed Go and pinned Lean/Lake availability | Text or JSON diagnosis |
| `koto ir [-check] -o endpoint.kir source.koto` | The saved or exported graph represents the source at every reachable address | Portable image and Lean companion, or a read-only verification result |
| `koto check [-json] [flags] source.koto` | Source typing and exact residual obligations with Lean | Text summary or JSON with exact residuals and proof identity |
| `koto compile -binding host.json -host directory -o target.go [flags] source.koto` | Source typing, concrete host signatures, Go structure, and Lean certificate | Go, `.proof.lean`, and `.json` files; text summary |
| `koto verify -binding host.json -host directory -target target.go [flags] source.koto` | Saved artifacts against current inputs, Go, and Lean | Text summary |
| `koto trace -events trace.json [flags] source.koto` | Reported execution prefix and exact source/loan residuals with Lean | JSON report |
| `koto help [command]` | Command lookup | Usage and flags |

`-h` and `--help` also show help, including after a command. Help exits successfully and needs no source file or installed Lean toolchain. Errors go to standard error and exit with status 1; help and successful results go to standard output.

Put flags before the source path. `compile` and `verify` accept `-binding` and `-host`; `compile` requires `-o`, and `verify` requires `-target`. `check`, `compile`, `verify`, and `trace` accept `-timeout` for Go and Lean subprocesses, with a two-minute default. Each subprocess allows up to one additional second for captured-pipe cleanup. Source parsing precedes the timer; in-process work such as Go type checking is not interrupted by it. See [timeout behavior](tooling.md#timeouts) for the cancellation boundary. See [developer tools](tooling.md) for building both binaries, formatting stdin, CI formatting checks, and the JSON check and diagnostic schemas.

### Host Selection

The compiler requires an existing host package; `-o` or `-target` must name a non-test Go file directly in that package, admitted by the selected Go command's build environment, including settings in `GOENV` and build tags in `GOFLAGS`. Caller overlays must leave the output path unmapped so that publishing the generated file affects subsequent builds. Dependency selection follows Go's automatic vendor/readonly mode or an explicit `-mod=vendor` or `-mod=readonly` in `GOFLAGS`. An explicit `-mod=mod` is checked as readonly, so validation does not enable module updates. Host dependencies must already be available, including in a selected vendor tree. Cgo host source and promoted or interface host methods are outside this binding fragment.

### Compilation and Verification

`check` runs both the frontend check and a fresh Lean check. `compile` also recognizes the emitted Go control structure and compiles the prospective host package through a temporary Go overlay. This replaces stale output for checking and preserves any caller overlay configured in `GOFLAGS`. Package or dependency build errors, including module-language violations and missing embedded files, reject compilation. Concrete method checking uses those same selected source contents, module language version, target sizes, and dependency exports. All validation finishes before output is replaced. Filesystem failures during replacement are reported; the three output files are not a transactional filesystem update. Exhausted time or Lean proof budgets mean validation did not finish, not that no valid realization exists.

`verify` reads the saved Go file and recognizes its actual control structure and actions. It requires the adjacent `.proof.lean` file to match the canonical source/target claim before starting Lean; arbitrary edited Lean text is not evaluated. It compares the `.json` record with current source, binding, target, proof inputs, host files/signatures, target environment, residual obligations, claims, and assumptions, then reruns fresh host and Lean checks. Unknown JSON fields and trailing objects are rejected. Artifact paths are not rewritten on success or failure. Hash agreement alone never constitutes acceptance.

Use the [standalone acceptance command](validation.md) to check the whole distribution, including regression cases for altered artifacts.

### Trace Checking

`trace` accepts both finite fragments. Branching traces carry successful bound Bool receive values and check the selected path together with resource loans.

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

This also applies inside nested or statically unselected branches. A value must be bound by an earlier receive in the same scope or an enclosing scope.

An unknown action points to its first character. Missing syntax at the end of a file names the missing token or terminal form. Invalid flags and missing compile options are reported before source files or proof tooling are accessed. Trace diagnostics identify the events file; replay errors include the event index. A blocked release also identifies its source location and the live request's token and generation.

Common diagnostics and next steps:

| Diagnostic | Next step |
|------------|-----------|
| `required toolchain ... is not installed` | Use an environment with the exact version in [lean-toolchain](lean-toolchain). |
| `host build ...` or `host typing: ...` | Fix the reported Go error; check bound methods against the [host signatures](#concrete-host-contract). |
| `output filename is excluded by the active Go build environment` | Choose a filename admitted by the selected GOOS, GOARCH, and build tags. Files beginning with `_` or `.` are excluded. |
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
| `nil` | `false` | One action committed and the position advanced; further actions remain. |
| `nil` | `true` | The source program is complete and its result is valid. Residual resource/session obligations still apply. |

`progress` is the exact value returned by the host for that poll; the machine does not accumulate it. A Boolean `result` is a placeholder until `done` is true. The final successful action returns the constant source result. Subsequent terminal polls return zero progress, that result, `done=true`, and `err=nil`, without calling the host. A program with no actions completes on its first poll; it still requires a session declaration and a return statement.

The [sequencing example](examples/compiler/README.md) commits four actions in four successful polls; only the fourth reports `done=true`. In `F_branch`, the same `Step` signature returns the selected path's value, rather than a constant source result. The [branching example](examples/branching/README.md) retains its received Boolean in the program counter and checks both outcomes.

The caller must use one owner, avoid copying a live machine or polling it concurrently, and retain the same host/resource identities across polls. Go does not enforce these affine obligations. Remaining resources stay with the host/caller after completion. There is no automatic cleanup or cancellation.

Execution contains a program counter and direct concrete method calls. There is no Koto interpreter, runtime syntax tree, closure, interface dispatcher, or duplicate result store. The host and selected protocol retain all necessary state. Development-time parsing, checking, certificates, and process management may allocate; they are absent from generated execution.

## Evidence and Trust Boundary

For output `plan.go`, the compiler writes:

| Artifact | Meaning |
|----------|---------|
| `plan.go` | Recognized concrete Go state machine |
| `plan.go.proof.lean` | Exact initial program/state, residual result, recovered target and fragment-specific checked theorems |
| `plan.go.json` | Source/binding/target/proof-input hashes, checked host-file hashes and signatures, GOOS/GOARCH, residual obligations, checked claims, and assumptions |

`host_typing.source_sha256` identifies the selected host Go sources. `host_typing.embedded_sha256` identifies the external files that Go selects for `//go:embed` in that package. Both use package-relative names and the bytes selected by the active overlay. Recompile hosts with embedded data to add these hashes to older reports.

When a selected file is one of the three compiler outputs, `host_typing.embedded_outputs` records its logical name and its role as target, certificate or report. Go resolves patterns against the prospective outputs and the caller's overlays, including on a first build. Verification checks target and certificate bytes and compares an embedded report with its canonical JSON. Assembly, transitive dependencies, host behavior and final executable linking retain their separate trust boundaries.

Every compilation builds an embedded, self-contained copy of the proof library in a fresh temporary directory. It runs the whole-library transitive axiom audit, then checks the certificate. It uses no existing project proof cache. For `F_seq`, Lean proves that the encoded source checks to the recorded residual, its lowering equals the actions recovered from actual Go call sites, and every admitted machine run preserves the source obligations.

The fourth theorem gives the recovered target's [conditional polling bound](realization/progress.md) for any supplied noncommit limit and admitted run satisfying it. It does not assert that the concrete host meets that limit.

For `F_branch`, evidence uses `koto/F_branch/3`. Its certificate checks all-arm named-source admission, specialization, tree typing, the recovered graph, same-reply tree and surface executions, residual preservation and exact return semantics. It also derives a conditional polling bound using maximum path length. The specializer's proposed tree is checked against a separate source encoding; the graph relation is checked independently of the Go emitter. Parsing and direct source encoding remain trusted frontend steps. See the [surface theorem map](realization/specialization.md#checked-connection) and [graph theorem map](realization/branching.md#control-graph-and-proofs).

For a [recurring role](realization/roles.md), evidence uses `koto/role-go/1`. Each graph entry identifies a state and its data. The certificate checks the normalized body against the recovered graph, including both replies and the invariant at each reachable entry. The report's terminal residual is empty because exit requires close and release. During recurrence the resources remain with the running role. Inspect `koto check -json` for those bindings and the public wire schema.

The trusted correspondence includes the source parser and Lean encoding, Go target recognizer, Go type checker/compiler, host contract, and caller ownership discipline. The emitter's output is checked, but the recognizer is not itself mechanized. Hashes identify inputs; they are not signatures or proof of an unchanged future host. Recompile after changing any source, binding, host, compiler, or proof library. Editing output invalidates its evidence.

The proved cost is additive logical action cost for the flat lowering. [Example measurements](examples/compiler/README.md) compare the same polling plan on the same toolchain. Neither establishes general physical cost preservation, kernel retirement, network conformance, or deadlines.
