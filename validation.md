# Standalone Acceptance

Run the commands below from the repository root with Go 1.27+.

## Executable release contract

| Surface | What Lean checks | What the host or toolchain supplies |
|---|---|---|
| Finite sequencing (`F_seq`) | Typed send, receive, close and release, the exact residual and lowering, and an additive logical action cost. | Source parsing and encoding, the Go call recognizer, and the meaning of each host commitment. [Compiler contract](compiler.md#evidence-and-trust-boundary) |
| Finite branching (`F_branch`) | All-arm source typing, Boolean specialization, runs under the same replies and exact branch returns. | The frontend encodes the source. The host supplies the observed replies and preserves uncommitted work. [Branch correspondence](realization/branching.md#control-graph-and-proofs) |
| Typed joins | Both arms supply the continuation's scalar values and owned resources. Reuse of a continuation preserves the operations on each path, including the identity and order of releases. | The physical binding must identify the corresponding owners. [Join rules](realization/branching.md#passing-arguments-to-a-common-continuation) |
| Portable endpoint (`.kir`) | The independent reader checks the file, its graph and its correspondence to the encoded source. A different graph can implement the same source. | Source parsing and its encoding remain in the trusted frontend. [Artifact replay](realization/endpoint-ir.md#export-and-replay) |
| Direct Go and five host-driven targets | Direct Go checks calls recovered from the emitted code against the source. Projection checks offered operations and next addresses and reproduces each selected artifact. | Go, C++17, C#, TypeScript and WebAssembly execute through their own compilers or engines. Native probes exercise their entry points. [Target contract](realization/endpoint-ir.md#project-to-a-host-driven-target) |

For one framed sender, Lean follows the accepted receipt across worker handoffs and an arbitrary finite sequence of release polls. The first matching, settled record lets the sender return its buffer. The example supplies an independent proof export and a Linux execution. [Framed send](examples/framed/README.md) · [Broader calculus obligations](metatheory/properties.md)

## Running acceptance

GitHub Actions checks pushes and pull requests to `main`, tags beginning with `v`, and manual runs. The Go 1.27 and stable Go jobs vet and race-test the compiler and multiplayer host, check the pinned Lean proofs, and run all four shot and dive combinations through the generated Go referee. [Penalty kick](examples/penalty-kick/README.md) · [CI workflow](.github/workflows/ci.yml)

The Go 1.27 job runs 32 lobby rooms over pipes. The stable job runs the same rooms over loopback TCP and executes all five targets. It installs TypeScript and requires the generated endpoints to pass strict type checking. Both jobs replay recorded calls against the inferred protocol after a lost acknowledgment and a worker handoff.

The native runtime job uses the Atomix Go toolchain selected by the framed example’s urex release. It runs the generated and handwritten senders on a Linux 6.18+ io_uring socket and replays 32 rooms over bounded session queues. A separate job checks the receipt proof against the same urex sources and publishes `framed-receipt-proof`. Tag and manual runs download that artifact on a fresh runner and replay it with the pinned Lean kernels. [Framed sender and replay instructions](examples/framed/README.md#check-the-receipt-proof)

On branch pushes and pull requests, the proof audit checks that the library passes and that an unapproved axiom or a missing theorem fails. Tags and manual runs exercise the same controls through the full standalone validator, including the TCP lobby.

The native target probes execute every address in a Boolean branching
endpoint and a Unit endpoint, including pending replies, both received bits,
terminal values, resource indices and invalid addresses. Select installed
toolchains by extension. Go, C++17, a .NET SDK and Node with TypeScript
stripping and WebAssembly support cover all five targets. When `tsc` is on
`PATH`, the TypeScript probe also checks both endpoints with `--strict` and
`--noUncheckedIndexedAccess`.

The same suite probes a closed identity utility and a higher-order
body with a repeated callback and an unused declaration. It checks
return identity, callback order, propagation of fresh answers and a
host exit inside the second call. The C++ probe moves an exclusively
owned pointer through the sequence. The WebAssembly probe also runs a
module with two calls exchanged and another with an altered import name.
The byte decoder reports the first module's changed order and rejects
the second module's import table. The binding probe installs one named
callback at two imports, leaves an uncalled import free and checks a
conflicting request at a repeated slot. A separately encoded module
uses five-byte integer fields and carries metadata before, between and
after its standard sections. The native engine executes its calls and
the certificate checks the original file, including its metadata.
The identity probe instantiates a module with no import section and
checks that it returns the caller's exact reference. A companion for
that file rejects the encoding with an explicit empty import vector.
[Utility probes](examples/targets/utility_test.go)

```sh
GOWORK=off KOTO_NATIVE_TARGETS=go,hpp,cs,ts,wasm go test -count=1 -timeout 90m ./examples/targets
```

The core gate also checks principal constructor inference and three fifteen-role
lobby manifests, including one with half its peer names supplied. To include the native
application, run
`GOWORK=off go run ./cmd/koto-validate -lobby -timeout 2h`. This additionally
checks four generated hosts, runs the vendored application under the race
detector and compares per-role wire frames against the Lean predictions with
handoff enabled and disabled. An additional mixed-vote run loses each table’s first receive acknowledgment and retries the spent ticket. It repeats the mixed vote after installing all
four machines from portable images, including the referee derived from its
two ballot handlers and final release frame. Core acceptance also replays the saved echo
image, traces it, and requires independent Lean rejection of a changed return.
[Multiplayer example](examples/lobby/README.md) · [IR replay](realization/endpoint-ir.md)

Select `-lobby=tcp` for loopback TCP or `-lobby=sess` with the Go 1.27+ Atomix
compiler for bounded session queues. Plain `-lobby` uses pipes. The selected
transport runs the same source and portable-image predictions, including
worker handoff. The TCP gate also moves each table after it has read a
ballot and before it writes the receipt. It checks unanimous and split votes
against the link results and counts the bytes actually sent. The race suite
replays the proof for a ballot that spans several polls.
[Waiting for a receipt](examples/lobby/README.md#waiting-for-a-receipt) · [Session transport](examples/lobby/README.md#bounded-session-transport)

The native lobby gate records all polls in the inferred room with a lost
worker reply. The TCP gate also records the mixed and unanimous rooms with
a forced yield after every byte. Lean independently reads the captured files
and checks the source calls, releases, returns and joint call intervals.
[Recorded-room replay](examples/lobby/README.md#checking-a-recorded-room)

The race suite replays FIFO certificates for idle rooms, undelivered messages,
portable endpoints and the eight-desk ring. With `-lobby=sess`, the validator
compiles both ballot policies. It checks 32 rooms that start with twelve
slots and 32 that resize to eight slots while the deciding votes are in flight.
It also checks two live-cut reports against the installed roles. In 32 stopped
rooms it observes the send made possible by adding a slot. In 32 rooms that
have published their deciding votes, the successor worker moves those votes
from forty slots into eight and checks each desk's return. Another 32
rooms collect progress reports before handoff. They check the change with
both empty queues and deciding ballots still in transit.
[Ballot ring](examples/lobby/README.md#moving-a-queue-slot)

To exercise a change of endpoint code while votes are in flight, run the
following gate from the repository root. It compiles both referee policies
and the candidate player, derives the report conditions from the installed
role files, and compares every participant's messages and return with the
original room under the Go race detector. The player case installs from
its sibling's report. `KOTO_PROOF_TIMEOUT` sets the limit for each fresh
certificate build. [Running role changes](examples/lobby/revision.sh)

```sh
KOTO_PROOF_TIMEOUT=30m sh examples/lobby/revision.sh sess
```

## Go statement coverage

Open a CI run to read the coverage table for each Go version. Each table reports two percentages, one for the root module and one for the nested lobby module. The race tests instrument all packages in their module, so a lobby test also counts the code it exercises in the player or referee package. The proof audit and framed runtime have their own checks. [CI runs](https://github.com/hayabusa-cloud/Koto/actions/workflows/ci.yml)

Download and unpack the run’s `go-coverage-1.27.x` or `go-coverage-stable` artifact. From the corresponding Koto source tree, inspect either profile by function. Use the absolute path to the unpacked files so the lobby command can change directories.

```sh
go tool cover -func=/path/to/koto.cover
go -C examples/lobby tool cover -func=/path/to/lobby.cover
```

## A Pending Exception

The pending-exception example checks the difference between exposing an
operation, answering it and disposing of its saved close. Run its nine
theorems and transitive axiom checks from the repository root with the
pinned toolchain. [Example](examples/suspension.lean)

```sh
lake build Proof.Audit
lake env lean -DwarningAsError=true examples/suspension.lean
```

With the same built library, run
`lake env lean -DwarningAsError=true examples/environment.lean` to
check the open-environment criterion and its single-message witness.
[Observable inputs](examples/environment.lean)

Standalone acceptance checks all three examples. To run the consumer
test and its source typing witness separately, use
`lake env lean -DwarningAsError=true examples/indices.lean`.
[Proof and separating sender](examples/indices.lean)

## Static Check

For documentation-only changes:

```bash
GOWORK=off go run ./cmd/koto-validate -static
```

This checks Go and Koto source formatting, inline Markdown links, local file/heading targets,
closed code fences, and reachability of every Markdown document from README.
It needs no Lean installation. Link targets must belong to the checked file
selection; excluded metadata or caches cannot satisfy them. Absolute paths
and links outside the distribution are rejected. The checker follows this
repository's Markdown conventions; it is not a general CommonMark parser and
does not fetch external URLs.

Heading anchors use the first available numeric suffix when names collide,
including collisions with numbered headings. Custom HTML anchors remain link
targets and do not affect automatic heading numbering, following
[GitHub's section-link rules](https://docs.github.com/en/get-started/writing-on-github/getting-started-with-writing-and-formatting-on-github/basic-writing-and-formatting-syntax#section-links).

## Full Acceptance

For implementation, proof, or distribution changes, use a native race-enabled
Go target with its C compiler and the exact toolchain in
[lean-toolchain](lean-toolchain) already installed:

```bash
GOWORK=off go run ./cmd/koto-validate
```

The command copies the distribution into a temporary directory, excluding
`.git`, `.lake`, and `.beam` entries within it, including linked-worktree `.git`
files. Static checking uses the same file selection. Both reject remaining
symlinks and special files before reading their contents.

The temporary directory must be outside the source tree, including after
resolving symlinked path ancestors. If TMPDIR points inside the distribution,
set it to an external directory before running acceptance; nested staging is
rejected before copying any source files.

The gate then runs:

1. Go/Koto formatting and local documentation checks. Koto formatting checks
   frontend syntax; it does not imply source typing or proof acceptance.
2. Module identity through `go mod edit -json`, which parses the staged
   `go.mod` without rewriting it. The module must be `code.hybscloud.com/koto`;
   comments, directive order, and quoted paths follow Go's module syntax.
3. `go vet ./...`.
4. `koto doctor -json` for installed Go and pinned Lean/Lake availability.
5. `go test -race -count=1 ./...` with Lean required and the remaining validation time as the test timeout. CLI tests pass their remaining test budget to each fresh proof build.
6. `koto infer` on a pair of injections and `koto check -json` on the sequencing and branching examples.
7. `koto verify` on both saved compiler examples and `koto ir -check` on the saved echo image and proof against its current source.
8. `koto trace` on cancellation, release through an owned local, branching receives, and the checked release table for a pending two-buffer borrower.
   The gate also specializes the [pure utility](examples/pure.md), rechecks the emitted result and proof, and compares the projected argument and two removed calls with the expected output.
9. `koto target` generates a WebAssembly module from the saved echo image and rechecks it with its Lean companion. The race suite executes the two finite target examples with Go when no other native toolchains are selected. Source-refinement tests check the supported Go operations and require Lean rejection of altered inputs.
10. `koto relocate` verifies the true branch of the revised echo, derives its nine-row resume table and rechecks the saved files. Tests cover converging paths, a changed future return, a wrong path to an equal continuation, substituted source bytes, edits to either saved artifact and a host that embedded a different table.
11. `koto link` on two multiplayer vote outcomes with explicit and inferred wiring. The validator compares the checked participant digests, returns and messages of the two mixed-vote manifests. The optional `-lobby` gate also checks the native Go realizations and transferred workers.

The FIFO tests check how a host can choose individual queue widths from
delayed reports. The Lean replay includes a stopped room, an increase that
would enable a waiting sender, and a wide queue whose roles can send only
two messages. It also checks that turns on other lanes can run while a
worker holds a queue for transfer. The `-lobby=sess` gate exercises these
moves with the compiled eight-desk ballot. [Reading a monitor](realization/linking.md#choosing-a-width-after-the-reports-arrive)

The test suite checks fresh standalone Lean inputs, the transitive axiom audit,
rejection of invalid proof claims, source/target recognition, host bindings,
artifact tampering, source/loan traces, false final-state rejection, and
generated/direct execution correspondence. It also checks formatter round trips,
comment preservation, no-write rejection, help without toolchains, and JSON
reports. Reports with polling budgets also check exact credit and bounds, including
bounds larger than 64 bits; altered counts, credit, and wrapped bounds must
fail Lean checking. An absent
pinned Lean toolchain fails acceptance. Go workspace, automatic toolchain
selection, proxy downloads, user GOENV, and caller GOFLAGS are disabled in
child checks; version-control stamping is explicitly disabled because the copy
has no repository metadata. The validator omits the checkout’s `.lake` directory.
Go and Lake can reuse their local build artifacts. Each endpoint check runs Lean
on its own certificate. The validator removes the temporary copy when it finishes.

`PASS static` confirms only formatting and documentation checks. Full success
ends with `PASS standalone acceptance: ...`. A failure stops the gate. For a
subprocess failure, inspect the last `RUN` line and its diagnostic.

## Options and Environment

`-root directory` selects another Koto distribution in either mode. The full
gate's `-timeout` defaults to `10m` for the combined subprocess phase after
copying and static checks. Captured-pipe cleanup allows up to one additional
second per subprocess. Cancellation targets the immediate subprocess; its
descendants may continue. See [timeout behavior](tooling.md#timeouts).
Each Go test command and each Koto command launched by the validator receives
the time remaining before the same deadline.

`-h` and `--help` print usage to standard output and exit successfully without
reading the distribution or starting tools. Invalid flags, positional arguments,
and nonpositive timeouts fail with status 1 and a diagnostic on standard error
before validation begins. A built validator can run `-static` without Go or Lean
on PATH; the full gate requires both. See [developer tools](tooling.md) for building
the binary and selecting a source distribution from another directory.

Acceptance leaves original source and saved artifacts unchanged. Successful
working-tree checks do not establish that all files have been included in a
published distribution.

The saved example evidence identifies Linux/amd64. On another native target,
first regenerate it with the [compile command](examples/compiler/README.md#run)
under that target. Verification deliberately rejects mismatched environments.
This gate does not run urex or claim real-kernel, network, timing, or general
physical-cost validation.

## Troubleshooting

| Diagnostic or symptom | Next step |
|-----------------------|-----------|
| `Koto source needs formatting` | Run `koto fmt -w` on the named file; formatting changes require recompilation of any source-bound evidence. |
| `staging directory must be outside source` | Set `TMPDIR` to a directory outside the selected distribution, including after resolving symlinks. |
| `distribution entry must be a regular file` | Check the named entry. Supply regular files and directories in the distribution; selected symlinks and special files are rejected. |
| `required toolchain ... is not installed` | Run in an environment with the exact version in `lean-toolchain`; the gate does not install it. |
| A test reaches its 300-second limit | Inspect the stalled test and its subprocess output. The incomplete run supplies no acceptance evidence. |
| `evidence mismatch: ...` | Review the named changed input and follow the [compiler recovery guidance](compiler.md#diagnostics). Regenerate the saved example for the current native target when required. |
