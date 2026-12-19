# Portable endpoint IR

A `koto/ir/1` image carries the local endpoint source and a finite graph of closed instructions in a `.kir` file. An agent can produce the graph, choose its addresses and share equal continuations. Koto checks it against the source contract before compiling it. The file and its Lean companion travel without the original source file, the binding or the Go host. [Example image](../examples/branching/echo.kir) · [Example proof](../examples/branching/echo.kir.proof.lean)

[Finite protocols](ports.md#replay-a-protocol-image) also use `.kir`. Their `koto/protocol/1` images have a canonical encoding and a separate reader.

## Export and replay

Run these commands from the Koto distribution with the pinned Lean toolchain.

```bash
GOWORK=off go run ./cmd/koto ir -o /tmp/echo.kir examples/branching/echo.koto
GOWORK=off go run ./cmd/koto ir -check -o /tmp/echo.kir examples/branching/echo.koto
GOWORK=off go run ./cmd/koto check -json /tmp/echo.kir
lake build Proof
lake env lean -DwarningAsError=true --run /tmp/echo.kir.proof.lean /tmp/echo.kir examples/branching/echo.koto
```

The last command runs independently of the Koto executable. Lean checks the companion's theorems, reads the saved JSON, and compares every instruction and the embedded source bytes with the proved values. With a source path it also reads that file as bytes and checks it against the same witness. Omit the source path to replay just the image and companion. `koto check` reconstructs and checks the claim directly from a lone image.

If you already have an image, give `ir` the same path twice to add or refresh its proof. For example, try the echo with [relocated addresses](../examples/branching/echo-relocated.kir).

```bash
cp examples/branching/echo-relocated.kir /tmp/relocated.kir
GOWORK=off go run ./cmd/koto ir -o /tmp/relocated.kir /tmp/relocated.kir
GOWORK=off go run ./cmd/koto ir -check -o /tmp/relocated.kir examples/branching/echo.koto
```

The export writes only `/tmp/relocated.kir.proof.lean`. With a different destination, `ir` copies the supplied image byte for byte and writes the proof beside the copy. Both forms preserve the author's JSON formatting and instruction addresses for finite endpoints and recurring roles.

`ir -check` leaves both files untouched. It checks the saved addresses against the source you are editing and requires an exact match for the embedded source bytes and the generated Lean companion. When you supply an image as the reference, its instruction layout must also match. JSON whitespace can differ.

## Wire format

Version 1 encodes a three-element JSON array in UTF-8. In order, it contains the string `"koto/ir/1"`, the local source as a string, and the instruction array. Koto rejects malformed UTF-8 before extracting the source. Position zero is the entry. A value is `null` for Unit or a JSON Boolean. A resource identifier is its zero-based declaration index in the source.

| Instruction | On a successful poll |
|---|---|
| `["send", value, next]` | Send the closed value and continue at `next`. |
| `["recv", "Unit", next]` or `["recv", "Bool", next]` | Receive and discard the payload, then continue at `next`. |
| `["branch", yes, no]` | Receive a Boolean. Continue at `yes` on true and `no` on false. |
| `["close", next]` | Close the session at its end and continue at `next`. |
| `["release", id, next]` | Release the owned resource and continue at `next`. |
| `["return", value]` | Return the value without polling the host. |

Each successor is an in-range integer address. A pending poll keeps its address. Every instruction must occur on some source path. For finite sources the checker follows both Boolean outcomes and verifies the exact operation and value at each address. This excludes reachable cycles and preserves returned values, residual ownership and the conditional poll bound. Backward edges to a finite continuation and multiple incoming edges are valid. [Graph representation](../Proof/Branch.lean) · [Coverage and independent reader](../Proof/EndpointImage.lean)

[Recurring roles](roles.md) use the same wire format and host ABI. The embedded `role` source selects a canonical cyclic layout. The checker re-derives all rows and checks reentry at the end of each session word. Use `link -repeat` for their synchronous composition. The finite trace checker, alternative hand-authored layouts and the termination result below apply to finite sources.

When a host keeps polling and completes each action immediately, every checked finite endpoint reaches a return instruction. Such an endpoint can preserve the termination of a pure, closed `Unit` call exactly when the call itself returns. Given a proof that the call returns, one `return` instruction suffices. A well-typed recursive call that unfolds to itself has no such endpoint, even with extra resources in the initial state. This criterion observes termination. The number of source calls is a separate cost. [Checked criterion and recursive example](../examples/utility-costs.lean)

When the suffix never reads a named receive, elaboration builds that suffix once. Both outcomes still appear in the branch instruction. For example, eleven unused Boolean receives followed by close and return produce thirteen rows. Export also shares equal closed suffixes found after specialization. The 4,096-node construction budget includes returns. Direct source compilation keeps its original preorder addresses for programs whose expanded layout fits the budget. [Specialization proof](../Proof/SharedReceive.lean)

A resource-valued `let` contributes zero instructions. For `let held = payload; release held;`, the release operand is the declaration index of `payload`. The source witness retains both names and checks the move and consumption in every syntactic arm. This also applies to arms discarded during specialization. [Named elaboration](../Proof/OwnedSurface.lean)

## Compile, trace and link

```bash
koto compile -binding host.json -host host -o host/machine.go endpoint.kir
koto verify -binding host.json -host host -target host/machine.go endpoint.kir
koto trace -events trace.json endpoint.kir
```

The Go emitter follows the supplied graph. The target recognizer checks the recovered operations and addresses against it. Generated machines store one program counter and call concrete host methods directly. Sharing requires no runtime lookup. Trace positions refer to the supplied layout. A link manifest may name `.kir` and `.koto` roles together. The link certificate instantiates the shared history on each supplied graph. Reports and compiled evidence hash the exact input file selected for each role.

The proof relies on the textual source parser and its encoding into the Lean surface syntax. Concrete host methods supply the specified resource and session behavior. [Source correspondence](specialization.md) · [Checked multiplayer execution](../examples/lobby/README.md)

## Project to a host-driven target

`koto target` accepts endpoint source or a portable image. With a `.koto` file, it builds the same compact graph as `koto ir`. With a `.kir` file, it preserves the instruction addresses in the image. Use `-` to read either format from standard input.

The output extension selects Go (`.go`), C++17 (`.hpp`), C# (`.cs`), TypeScript (`.ts`) or WebAssembly (`.wasm`). For example, generate the referee in TypeScript and check the saved code and certificate against the same source read from standard input.

```sh
out=$(mktemp -d)
source=examples/penalty-kick/referee.koto
koto target -timeout 30m -o "$out/referee.ts" "$source"
koto target -check -o "$out/referee.ts" - < "$source"
```

The certificate records the checked graph. In the same shell, use Lean to reproduce the TypeScript file and compare it byte for byte. Then change the output extension to render the same referee in Go.

```sh
lake build Proof
lake env lean --run "$out/referee.ts.proof.lean" "$source" "$out/replay.ts"
cmp "$out/referee.ts" "$out/replay.ts"
lake env lean --run "$out/referee.ts.proof.lean" "$source" "$out/referee.go"
go build "$out/referee.go"
```

Two inputs can produce identical code and different certificates. A source certificate checks the original source bytes. An image certificate checks the embedded source and instruction rows. When running `koto target -check`, supply the same kind of input used to generate the files. The translation from source to terms uses the Koto parser.

The driver owns the current address, starting at zero, and the complete host observation. The artifact exposes two functions over signed 32-bit integers.

| Call | Meaning |
|---|---|
| `KotoOffer(pc)` | Returns the pending action or final value. Tags 0, 1 and 2 return Unit, false and true. Tags 3, 4 and 5 send Unit, false and true. Tags 6 and 7 receive Unit and Bool. Tag 8 closes the session. Tag `9 + i` releases the resource declared at index `i`. |
| `KotoNext(pc, committed, received)` | Zero commitment keeps the current address. On commitment, a nonzero received Boolean selects the true successor. A terminal row keeps its address. Either function returns `-1` for an invalid address. |

Poll the offered operation once. Retain its progress and complete control or error payload. In the finite endpoint contract only an `ok` commitment advances the session and authority state. A terminal offer already contains the return value. The table has three cells per instruction. C# and TypeScript initialize an array at type or module load. Wasm keeps the table in private linear memory.

The Go projection uses package `endpoint`. C# exposes static methods on `KotoEndpoint`, and the C++17 header defines functions in namespace `koto`. A browser client can import the JavaScript built from the TypeScript output or instantiate the WebAssembly binary directly. [One player compiled for each client](../examples/penalty-kick/README.md#compile-the-striker-for-a-client)

To link multiple C++ players or revisions into one executable, include each endpoint header in its own `.cpp` file and expose a host function for that player or revision. The generated functions and their table are local to the translation unit. Use the host function when callers need a shared function address.

```sh
koto target -o /tmp/echo.wasm examples/branching/echo.kir
koto target -check -o /tmp/echo.wasm examples/branching/echo.kir
lake build Proof
lake env lean --run /tmp/echo.wasm.proof.lean examples/branching/echo.kir /tmp/echo.ts
```

The last command independently reads the image and reproduces a target. The kernel checks row lookup, offered operations and the successor for each admitted machine step. Target templates, binary encoding, foreign compilers and physical host actions are separate trust boundaries. The direct Go compiler also checks a concrete Go host binding. [Row correspondence](../Proof/EndpointTarget.lean) · [Target emitter](../Proof/EndpointRender.lean) · [WebAssembly binary modules](https://webassembly.github.io/spec/core/binary/modules.html)

At a fixed layout, a Boolean branch with two edges to the same address has the same offer and successor cells as a Boolean receive that discards its value. Rewriting all such rows yields byte-for-byte identical output from the five host-driven renderers. The result compares the complete target artifact, including the Wasm binary. [Byte equality theorem](../Proof/SharedReceive.lean)

## Resume in another layout

An address belongs to the graph running in the host. Pass either revision to `koto relocate` as a `.koto` source or a `.kir` image. Source selects the compact addresses used by `koto target` and `koto ir`. An image supplies its own addresses. One input may come from standard input as `-`. Use `koto target -check` to confirm a saved client matches the chosen input. For a concrete Go host built with `koto compile`, compile and relocate the same images to pin its addresses. [Live change to a player](../examples/penalty-kick/README.md#change-a-player-during-a-round)

Both endpoints must have the same ordered resource bindings, initial session, result type and residual obligations. A destination qualifies when a single sequence of committed actions and replies reaches both addresses and every future sequence of replies exposes the same next operation or return. For example, `recv Bool;` and `recv Bool as vote;` both issue the Boolean receive. Naming the vote changes behavior only if some later operation or return depends on its value. The checker compares finite continuations recursively and folds a Boolean choice when its two continuations have equal behavior. [Endpoint behavior](../Proof/EndpointBehavior.lean)

For a driver that can reach several addresses, derive the whole table offline. If both replies reach the same old and new addresses with the same continuations, the search visits that pair once. The table selects the same first eligible destination as a search that follows every reply in order. [Ordered search theorem](../Proof/BehavioralRelocation.lean)

Suppose two votes lead back to the same receive in the old layout. An update can give each branch its own copy of that receive. If both copies offer the same future, the table picks the copy reached by the true vote, even if its address is larger. If only the false branch offers that future, it picks that copy. The search checks each reachable pair of addresses once and reuses the answer whenever the two paths meet again. Lean proves that every row agrees with an exhaustive search in reply order. [Ordered search proof](../Proof/RelocationSearch.lean)

For a large endpoint, a simpler check suffices when every old instruction has a single corresponding destination. The entry must map to the entry, and the map must preserve each operation, its operands and its ordered successors. Several old addresses may share a destination. Lean proves that this map gives the same resume table. [Layout map theorem](../Proof/LayoutMap.lean)

The following commands also reproduce the file using Lean alone.

```sh
koto relocate -o /tmp/resume.json examples/branching/echo.kir examples/branching/echo-revised.kir
koto relocate -check -o /tmp/resume.json examples/branching/echo.kir examples/branching/echo-revised.kir
lake build Proof.Audit
lake env lean --run /tmp/resume.json.proof.lean examples/branching/echo.kir examples/branching/echo-revised.kir /tmp/replayed.json
cmp /tmp/resume.json /tmp/replayed.json
```

`-check` compares the saved table and its companion with a fresh derivation from both inputs. For a single-address certificate, use `-check -pc` with the original address. Independent Lean replay takes the same input kind for each side. It checks the exact source bytes for a `.koto` input and the embedded source and instruction rows for a `.kir` input.

When a Go host embeds the table, add `-host-report target.go.json` to the table check. Koto compares the derived bytes with the digest recorded for this table's path relative to the host package. This matters when a Go overlay substitutes another file under the same name. Use `koto verify` to recheck the compilation report itself against the current host and build inputs. [Host input identity](../compiler.md#evidence-and-trust-boundary)

For this pair the JSON array is `[null,8,7,6,5,null,null,null,null]`. Index it by the current address in the old image. A number is the address to install in the revised image. A `null` means every destination fails at least one of the two conditions above. Two paths can converge at one old address. The table selects the first eligible destination in true-arm-first order. One common path suffices because every execution reaching the old address has the same remaining program. The companion reads both images before emitting the table. Ship it with that pair of layouts. [Table construction and exact domain](../Proof/BehavioralRelocation.lean)

To inspect a single address, replay the saved certificate for old address 2.

```sh
lake build Proof.Audit
lake env lean --run examples/branching/echo-change.proof.lean examples/branching/echo.kir examples/branching/echo-revised.kir
```

This replays the [saved change certificate](../examples/branching/echo-change.proof.lean) using Lean alone. To derive it again, run `koto relocate -pc 2 -o /tmp/change.lean examples/branching/echo.kir examples/branching/echo-revised.kir`.

The original echo returns the received Boolean. The revision echoes the same byte and returns true on both branches. After receiving and sending true, old address 2 can resume at new address 7. At entry, a false receive is still possible. At old address 6 the endpoint already owes a false return after close and release. Koto rejects the revision at both of those addresses. [Original echo](../examples/branching/echo.kir) · [Revised echo](../examples/branching/echo-revised.kir)

Lean checks both parsed programs and their graphs. The Go frontend supplies the source-to-term translation. For **every** actual old run reaching the address, the revised continuation is well typed in its live state. Joining that run to any revised suffix gives an execution of the original surface program with the complete reply history, including retries. Completed runs agree on the exact return. The same legal host events preserve the resource, session and loan states. Conversely, in the model where the host may supply either Boolean and deliver terminal reports for outstanding requests, any unequal behaviors admit a finite distinguishing observation from a typed state with distinct owners and no already-retired owned resource. [Replacement and physical observation theorems](../Proof/EndpointBehavior.lean)

Install the new target and its certified address together between polls, with exclusive access to the driver. Keep the same host binding, buffers, request identities, pending completions and loan ledger. The certificate's path is an offline witness. Subsequent polls resume directly at the certified address. Moving physical I/O to another host requires a separate transfer argument.

The multiplayer lobby also applies this check while a referee still owes two decisions to its peers. [Revise the referee during a round](../examples/lobby/README.md#revise-the-referee-during-a-round)
