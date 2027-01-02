# Portable endpoint IR

Edit a participant’s program in a `.koto` file. Export a `.kir` image when you need a particular instruction layout. For example, the [TypeScript and WebAssembly versions of the striker](../README.md#export-a-portable-endpoint) both wait for the verdict at address 1 because they were compiled from the same image.

A [`koto/ir/1` image](../examples/branching/echo.kir) contains the source text and a finite graph of instructions. Paths with identical remaining work can share an address. Keep the [Lean certificate](../examples/branching/echo.kir.proof.lean) with the image so another developer can [replay the proof](#export-and-replay) without the original source file or the Go host.

[Finite protocols](ports.md#replay-a-protocol-image) also use `.kir`. Their `koto/protocol/1` images have a canonical encoding and a separate reader.

## Export and replay

The [echo](../examples/branching/echo.koto) receives a Boolean, sends it back and returns it after releasing a buffer. From the repository root, use the [CLI built from this checkout](../README.md#from-source) to export the image and check the saved pair against the source.

```sh
out=$(mktemp -d)
src=examples/branching/echo.koto
koto ir -o "$out/echo.kir" "$src"
koto ir -check -o "$out/echo.kir" "$src"
```

To replay the saved certificate independently of the Koto executable, run Lean in the same shell.

```sh
lake build Proof
lake env lean -DwarningAsError=true --run "$out/echo.kir.proof.lean" "$out/echo.kir" "$src"
```

Lean reads the embedded source, reconstructs the program and checks the proposed instructions against it. Supplying `"$src"` also compares the original file byte for byte. Omit that argument if you only have the image and certificate. The JSON reader permits equivalent whitespace and escapes.

### Check an installed layout

After sending `true`, the [original echo](../examples/branching/echo.kir) closes at address 2. In the [relocated image](../examples/branching/echo-relocated.kir), the same close is at address 7. Both images implement the same source.

| Question | Command |
| --- | --- |
| Does the graph implement its embedded source? | `koto check -json saved.kir` |
| Do the saved image and certificate match this source file? | `koto ir -check -o saved.kir source.koto` |
| Does the saved pair also match the installed instruction layout? | `koto ir -check -o saved.kir installed.kir` |

The first command builds a proof from the image alone. Both `ir -check` commands compare the saved certificate with one generated for the saved graph. They require the exact source bytes and leave both files untouched. JSON whitespace outside the source string can differ.

Try the second check with the relocated echo. Passing the same image path twice to `ir` writes only its proof. The `cmp` command confirms that the image is unchanged.

```sh
out=$(mktemp -d)
saved="$out/relocated.kir"
cp examples/branching/echo-relocated.kir "$saved"
koto ir -o "$saved" "$saved"
cmp examples/branching/echo-relocated.kir "$saved"
koto ir -check -o "$saved" examples/branching/echo.koto
```

The source check succeeds. Run `koto ir -check -o "$saved" examples/branching/echo.kir` and Koto reports `instruction layout differs`. To move a live worker between the two layouts, [translate its address](#resume-in-another-layout).

You can also run `koto ir -o "$saved" - < "$saved"` to certify the complete file. If a script has already read a header from that stream, choose a separate output so the saved image contains only the bytes Koto checked.

If only the certificate differs after a compiler change, review the difference and use `koto ir -o "$saved" "$saved"` to refresh the proof while keeping the installed addresses. To retain the old proof, choose a different output path. Koto copies the supplied image byte for byte and writes a new proof beside the copy. Both forms work for finite endpoints and recurring roles.

## Instruction count

Consider an endpoint that receives a vote, sends it back and closes. Once the send commits, both paths have the same work left. Koto gives them one close and one return. The [echo](../examples/branching/echo.kir) also releases a buffer and returns the vote itself. Its two paths must remember different answers through both close and release. The [companion proof](../examples/branching/echo.kir.proof.lean) establishes a minimum of nine rows.

Read the `checked` list in `koto check -json` or look for these theorems in a generated proof. Both count instruction rows. Each answers a different question.

- **Can another layout of this program use fewer rows?** When every row is reachable and the instructions are distinct, [`image_quotient`](../Proof/LayoutMap.lean) rules this out. Every layout of the same specialized program with all rows reachable has a unique translation into this one that preserves the address reached by each history.
- **Could a different program do the same work in fewer rows?** A Boolean branch with equal destinations behaves like a receive that discards its reply. If the rows remain distinct after this identification, [`image_minimum`](../Proof/GraphMinimum.lean) rules out a smaller finite Koto table with the same offers and returns after every sequence of successful replies.

The [Lean reference construction](../examples/branching/layout.lean) builds both minima. For example, one path may discard a Boolean while another binds it and never uses it. These paths can require five rows to represent the specialized program and only four to reproduce its behavior. The four-row table represents the normalized program. The original source still needs the five-row image for exact replay.

A supplied image can contain duplicate instructions and still pass replay. In that case the same construction gives a smaller table. Neither bound measures native code size, execution time or host cost.

The stronger check also gives `image_round_trip`. Suppose two paths share a close at address 4 and a replacement has two copies of that close. The forward table picks one copy. If you reverse the move before polling, the reverse table must return to 4. Starting from a layout with two copies gives a weaker guarantee. Both copies can map to 4, so a trip back might reach the other copy.

The result applies to every successful relocation, even when a revision changes a different branch. If the entire endpoint behavior agrees, every reachable address has a destination. These results concern saved instruction addresses. The host still has to preserve the pending operation and its resources.

## Wire format

Version 1 encodes a three-element JSON array in UTF-8. In order, it contains the string `"koto/ir/1"`, the local source as a string, and the instruction array. Position zero is the entry. A value is `null` for Unit or a JSON Boolean. A resource identifier is its zero-based declaration index in the source.

The source may contain literal characters or equivalent JSON escapes. For example, `🎮` and `\uD83C\uDFAE` encode the same character. Koto and the standalone Lean reader reject malformed UTF-8 and unpaired surrogate escapes so that damaged input cannot match a literal `U+FFFD` in the proved source.

| Instruction | On a successful poll |
|---|---|
| `["send", value, next]` | Send the closed value and continue at `next`. |
| `["recv", "Unit", next]` or `["recv", "Bool", next]` | Receive and discard the payload, then continue at `next`. |
| `["branch", yes, no]` | Receive a Boolean. Continue at `yes` on true and `no` on false. |
| `["close", next]` | Close the session at its end and continue at `next`. |
| `["release", id, next]` | Release the owned resource and continue at `next`. |
| `["return", value]` | Return the value without polling the host. |

Each successor is an in-range integer address. A pending poll keeps its address. Every instruction must occur on some source path. For finite sources the checker follows both Boolean outcomes and verifies the exact operation and value at each address. This excludes reachable cycles and preserves returned values, residual ownership and the conditional poll bound. Backward edges to a finite continuation and multiple incoming edges are valid. [Graph representation](../Proof/Branch.lean) · [Coverage and independent reader](../Proof/EndpointImage.lean)

[Recurring roles](roles.md) use the same wire format and host ABI. Koto reconstructs the expanded layout from the embedded source. For a shorter image it also derives the [compact layout](roles.md#share-recurring-addresses). In either case every row must match, and Koto checks reentry at the end of each session word. Use `ir -compact -check` to require the compact layout and its proof. To compact an existing image, supply a separate output path. Alternative hand-authored layouts and the termination result below apply to finite sources.

Use [`trace`](execution.md#recurring-roles) for one role and [`link -repeat`](roles.md#recurring-composition) for a match. If several source branches share an instruction, trace diagnostics report the installed address and the location of the branch taken in the recording.

When a host keeps polling and completes each action immediately, every checked finite endpoint reaches a return instruction. Such an endpoint can preserve the termination of a pure, closed `Unit` call exactly when the call itself returns. Given a proof that the call returns, one `return` instruction suffices. A well-typed recursive call that unfolds to itself has no such endpoint, even with extra resources in the initial state. This criterion observes termination. The number of source calls is a separate cost. [Checked criterion and recursive example](../examples/utility-costs.lean)

When the suffix never reads a named receive, elaboration builds that suffix once. Both outcomes still appear in the branch instruction. For example, eleven unused Boolean receives followed by close and return produce thirteen rows. Koto also shares equal closed suffixes found after specialization. The 4,096-node construction budget includes returns. [Specialization proof](../Proof/SharedReceive.lean)

A resource-valued `let` contributes zero instructions. For `let held = payload; release held;`, the release operand is the declaration index of `payload`. The source witness retains both names and checks the move and consumption in every syntactic arm. This also applies to arms discarded during specialization. [Named elaboration](../Proof/OwnedSurface.lean)

## Compile, trace and link

```bash
koto compile -binding host.json -host host -o host/machine.go endpoint.kir
koto check -binding host.json -host host -target host/machine.go endpoint.kir
koto trace -events trace.json endpoint.kir
```

For a finite endpoint, `check`, `ir`, `compile`, `trace`, `link -replace` and `relocate` use one compact layout for the same `.koto` source. A supplied `.kir` keeps its own addresses. The Go recognizer checks the recovered operations and successors against the selected graph. Generated machines store one program counter and call concrete host methods directly. Sharing requires no runtime lookup.

A link manifest may name `.kir` and `.koto` roles together. The link certificate instantiates the shared history on each selected graph. Reports and compiled evidence hash the exact input file selected for each role.

The [finite reader](../Proof/FiniteText.lean) resolves names, ownership transfers, joins and delimited control. The [role reader](../Proof/RoleText.lean) reconstructs declarations, entry arguments, helpers and service laws. Both check the program before accepting its specialized graph. A host still has to implement the resource and session behavior of each call. [Source correspondence](specialization.md) · [Checked multiplayer execution](../examples/lobby/README.md)

## Project to a host-driven target

`koto compile` accepts endpoint source or a portable image. With a `.koto` file, it builds the same graph as the default `koto ir` export. With a `.kir` file, it preserves the instruction addresses in the image. Use `-` to read either format from standard input.

Use `-o` to choose the output path. Its extension selects Go (`.go`), C++17 (`.hpp`), C# (`.cs`), TypeScript (`.ts`) or WebAssembly (`.wasm`). For example, generate the referee in TypeScript and check the saved code and certificate against the same source read from standard input.

```sh
out=$(mktemp -d)
source=examples/penalty-kick/referee.koto
koto compile -timeout 30m -o "$out/referee.ts" "$source"
koto check -target "$out/referee.ts" - < "$source"
```

The certificate records the checked graph. In the same shell, use Lean to reproduce the TypeScript file and compare it byte for byte. Then change the output extension to render the same referee in Go. Give each replay a [fresh output path](../tooling.md#inputs-and-outputs).

```sh
lake build Proof
lake env lean --run "$out/referee.ts.proof.lean" "$source" "$out/replay.ts"
cmp "$out/referee.ts" "$out/replay.ts"
lake env lean --run "$out/referee.ts.proof.lean" "$source" "$out/referee.go"
go build "$out/referee.go"
```

Two layouts may implement the same source. When running `koto check -target`, supply the same kind of input used to generate the files. To inspect an existing delivery without writing a new target, give the saved projection certificate the source, image and installed file together.

```sh
koto ir -o "$out/referee.kir" "$source"
lake env lean --run "$out/referee.ts.proof.lean" --check "$source" "$out/referee.kir" "$out/referee.ts"
```

The [delivery check](../Proof/EndpointReceipt.lean) compares the complete file with the selected renderer. A changed retry instruction fails even if all table entries still agree. Use a trusted certificate and the matching proof library. Use `koto check -target` to reconstruct the certificate before checking an unfamiliar delivery. A Lean file is executable code.

The driver owns the current address, starting at zero, and the complete host observation. The artifact exposes two functions over signed 32-bit integers.

| Call | Meaning |
|---|---|
| `KotoOffer(pc)` | Returns the pending action or final value. Tags 0, 1 and 2 return Unit, false and true. Tags 3, 4 and 5 send Unit, false and true. Tags 6 and 7 receive Unit and Bool. Tag 8 closes the session. Tag `9 + i` releases the resource declared at index `i`. |
| `KotoNext(pc, committed, received)` | Zero commitment keeps the current address. On commitment, a nonzero received Boolean selects the true successor. A terminal row keeps its address. Either function returns `-1` for an invalid address. |

Poll the offered operation once. Retain its progress and complete control or error payload. In the finite endpoint contract only an `ok` commitment advances the session and authority state. A terminal offer already contains the return value. The renderer accepts 1 through 4,096 instructions. Each row contains an offer below 2³¹ and two in-range successors. Use signed 32-bit inputs on every target, including TypeScript. Any nonzero flag is true.

| Target | Interface and storage |
|---|---|
| Go | Package `endpoint` exposes two functions over an `int32` array. |
| C++17 | Namespace `koto` contains the functions and a constant table local to the translation unit. |
| C# | Static methods on `KotoEndpoint` read an array initialized with the type. |
| TypeScript | Module exports read an array initialized at load time. The caller supplies integer arguments in range. |
| WebAssembly | Two `i32` functions read private linear memory. Each row occupies twelve bytes, with three little-endian words. |

If the source contains a Go block, add `-portable` to both `compile` and `check -target` to use this interface. A browser client can import the JavaScript built from the TypeScript output or instantiate the WebAssembly binary directly. [One player compiled for each client](../examples/penalty-kick/README.md#compile-the-striker-for-a-client)

To link multiple C++ players or revisions into one executable, include each endpoint header in its own `.cpp` file and expose a host function for that player or revision. The generated functions and their table are local to the translation unit. Use the host function when callers need a shared function address.

```sh
out=$(mktemp -d)
koto compile -o "$out/echo.wasm" examples/branching/echo.kir
koto check -target "$out/echo.wasm" examples/branching/echo.kir
lake build Proof
lake env lean --run "$out/echo.wasm.proof.lean" examples/branching/echo.kir "$out/echo.ts"
```

The last command independently reads the image and generates TypeScript from it. Lean checks how the generated functions use the rows. For example, if a receive would block, `KotoNext` keeps the current counter without reading either successor. When the receive commits, the function reads just the successor for the received value.

The [driver proofs](../correspondence.md#source-fragment) interpret the generated text templates and WebAssembly instructions. They connect the result to the source program and check which cells each call reads. The [native probes](../examples/targets/delivery_test.go) also run the same Round histories on all five targets. A caller compares each requested operation with the pending offer before advancing. The two functions receive no sender identity. The [link check](../internal/verify/call_history_test.go) can detect two swapped senders even when both return `true`. Target compilers, engines and physical host actions require separate checks. [Row correspondence](../Proof/EndpointTarget.lean) · [Target emitter](../Proof/EndpointRender.lean) · [WebAssembly binary modules](https://webassembly.github.io/spec/core/binary/modules.html)

At a fixed layout, a Boolean branch with two edges to the same address has the same offer and successor cells as a Boolean receive that discards its value. Rewriting all such rows yields byte-for-byte identical output from the five host-driven renderers. The result compares the complete target artifact, including the Wasm binary. [Byte equality theorem](../Proof/SharedReceive.lean)

## Resume in another layout

A running endpoint can change code between polls if the new worker can finish the exchange the old worker started. For example, the [original echo](../examples/branching/echo.kir) returns the Boolean it received. The [revised echo](../examples/branching/echo-revised.kir) sends the same reply but always returns `true`. After a `true` receive, both versions owe the same work. While a `false` receive is still possible, the caller could tell them apart.

Keep the exact `.kir` installed in each worker. Two builds can agree on every message and still number the same close differently. If the running worker uses another layout, give `koto relocate` its installed image as the first input. Rebuilding the source alone cannot recover those addresses. Use `koto check -target` to check an artifact against its input. Either input to `relocate` may come from standard input as `-`.

From the repository root, derive a table for the two echo images and check it against both inputs.

```sh
out=$(mktemp -d)
old=examples/branching/echo.kir
new=examples/branching/echo-revised.kir
koto relocate -o "$out/resume.json" "$old" "$new"
koto relocate -check -o "$out/resume.json" "$old" "$new"
cat "$out/resume.json"
```

```text
[null,8,7,6,5,null,null,null,null]
```

Index the table by the old address. At address 2 the echo has already received and sent `true`. The new worker can continue at address 7. At address 6 the old worker still owes a `false` return after close and release. The `null` entry tells the host to keep the original worker. [Try both decisions on a live connection](../examples/branching/README.md#switch-on-a-live-connection).

### How Koto chooses a destination

Both endpoints must agree on their ordered resource bindings, initial session, result type and residual obligations. For a direct move, Koto checks two conditions.

1. One sequence of committed actions and replies can reach both addresses from their respective entry points.
2. After every possible sequence of future replies, both continuations offer the same next operation or return the same value.

One common history suffices because every run reaching a given address has the same remaining program. For example, `recv Bool;` and `recv Bool as vote;` both issue a Boolean receive. Naming the vote changes behavior only if a later operation or return depends on it. The checker folds a Boolean choice when its two continuations have equal behavior. [Endpoint behavior](../Proof/EndpointBehavior.lean) · [Table construction and exact domain](../Proof/BehavioralRelocation.lean)

Suppose two votes lead to one receive in the old layout and separate copies in the new layout. If both copies qualify, Koto picks the copy reached by the true vote, even if its address is larger. If only the false branch qualifies, it picks that copy. The search checks each reachable pair of addresses once. Lean proves that reusing the result gives the same table as an exhaustive search in reply order. [Ordered search proof](../Proof/RelocationSearch.lean)

For two layouts of the same specialized program, Koto can sometimes preserve the destination of **every** history. This is possible exactly when histories that meet at one old address also meet in the new layout. For example, if the old worker shared a close and the new worker split it, the old address alone cannot tell which copy the actual vote reached. The ordinary resume table can still select an equivalent copy.

Koto checks such a map one row at a time. Entry must map to entry, and operations, operands and ordered successors must agree. Several old addresses may share a destination. Lean proves that this check gives the same resume table and preserves the numeric driver's result across retries and rejected polls. [Layout map theorem](../Proof/LayoutMap.lean)

### Recover the exact destination

Use `koto relocate -history` when the host must recover the address the replacement would have reached on the actual replies. Choose both layouts before the first poll. Both must agree on every offer and return from entry. If a reply can distinguish them, Koto reports a path to the first difference.

For example, `[recv false, close, release ballot]` followed by `return true vs return false` means both layouts allow the same three operations but disagree on the result. The path includes the received bit if either worker uses it to choose a successor. When both discard it, the path shows `recv Bool`.

The [vote endpoint](../examples/branching/vote.koto) echoes a Boolean and returns Unit. After either send, the compact worker closes at address 3. The [other layout](../examples/branching/vote-split.kir) closes at 2 after `true` and at 5 after `false`. Ordinary relocation can use either close. To recover the exact one, [derive a history table](../examples/branching/README.md#keep-the-exact-destination) and keep a tag alongside the old address.

Start with `pc = 0` and `tag = 0`. Read `[destination, onFalse, onTrue] = history[pc][tag]` before each poll.

- On a commit, advance the old address and update the tag together. Use the received bit to choose `onFalse` or `onTrue`, even when the old endpoint ignores the Boolean. The two tags coincide for other operations.
- On a retry or a host-only event, keep both values. Stop polling at a return.
- To switch workers, use the current cell’s `destination`. Keep the outstanding operation, resource bindings and settlement ledger with their owner. No replay of an I/O call is required.

Each row lists the exact destinations possible at that old address. A single cell needs no extra information. Two cells need one bit, as at the shared close. This [lower bound](../Proof/EndpointHistory.lean) assumes arbitrary replies allowed by the endpoint and a decoder given only the old address and the tag. A more restrictive peer or another source of history can change the bound.

The host maintains the tag. Generating a table leaves the endpoint code unchanged. If tracking started too late and the distinguishing reply is gone, use ordinary relocation when an equivalent continuation suffices. The [recurring role example](roles.md#move-to-the-state-reached-by-this-match) uses the same table format.

### Checking one address

Use `-pc` when you know where the worker stopped. For the same two images, check address 2 and compare the result with the [saved certificate](../examples/branching/echo-change.proof.lean).

```sh
koto relocate -pc 2 -o "$out/change.lean" "$old" "$new"
koto relocate -check -pc 2 -o "$out/change.lean" "$old" "$new"
cmp "$out/change.lean" examples/branching/echo-change.proof.lean
```

To see why the table contains `null` at address 6, run `koto relocate -pc 6 -o "$out/refused.lean" "$old" "$new"`. The old worker has already echoed `false`. Koto shows only the work that remains.

```text
koto: no matching continuation at old address 6
  replacement address 3 diverges after [close, release payload]
  offers differ at addresses 8 and 1 (return false vs return true)
```

Here, the same exchange leads to address 6 in the old layout and 3 in the new one. Both allow the close and buffer release, but the revised echo would return `true`. Koto reports one such example after ruling out every eligible destination. If no exchange can reach the old address in a way the replacement can reproduce, Koto reports that there is no common committed path.

`-check` compares the saved artifacts with a fresh derivation. You can also replay either certificate with Lean alone. The reader checks exact source bytes for a `.koto` input and the embedded source and instruction rows for a `.kir` input. The table certificate takes one extra argument for the output file.

```sh
lake build Proof.Audit
lake env lean --run "$out/change.lean" "$old" "$new"
lake env lean --run "$out/resume.json.proof.lean" "$old" "$new" "$out/replayed.json"
cmp "$out/resume.json" "$out/replayed.json"
```

### Moving through several revisions

A sequence of changes can authorize a different set of moves from a direct change. Imagine three referees that receive a vote, send a decision and close. The first always sends `true`, the second echoes the vote and the third always sends `false`.

At `close`, the first two referees share a history with a yes vote. The last two share a history with a no vote. Each pair has the same work left. The first and third could never have sent the same decision, so a direct change fails.

```sh
out=$(mktemp -d)
for decision in true vote false; do
    printf 'session ?Bool.!Bool.end; recv Bool as vote; send %s; close; return ();\n' "$decision" > "$out/$decision.koto"
done
koto relocate -o "$out/direct.json" "$out/true.koto" "$out/false.koto"
koto relocate -via "$out/vote.koto" -o "$out/path.json" "$out/true.koto" "$out/false.koto"
cat "$out/direct.json" "$out/path.json"
```

```text
[null,null,null,null]
[null,null,2,3]
```

The second table allows a change at `close` or `return`. The earlier decision stands. No referee replays the vote or sends another reply.

Repeat `-via` in revision order. Each step starts at the address chosen by the preceding step. If any step refuses, the combined row is `null`, even if a direct move would have succeeded. The generated `path_exact` theorem checks this rule for every old address. Koto combines the tables offline, so the host makes one lookup and never runs the intermediate versions.

Use the same flags for `-check`. For independent replay, pass Lean the endpoints in execution order, followed by the output path.

```sh
koto relocate -check -via "$out/vote.koto" -o "$out/path.json" "$out/true.koto" "$out/false.koto"
lake env lean --run "$out/path.json.proof.lean" "$out/true.koto" "$out/vote.koto" "$out/false.koto" "$out/replayed.json"
cmp "$out/path.json" "$out/replayed.json"
```

### Installing the change

Install the new target and its certified address together between polls, with exclusive access to the driver. Keep the same host binding, buffers, request identities, pending completions and loan ledger. The host resumes directly at the certified address. Moving physical I/O to another host requires a separate transfer argument.

When a Go host embeds a table, add `-host-report target.go.json` to the table check. Koto compares the derived bytes with the digest recorded for the table's path relative to the host package. This also checks the bytes supplied by a Go overlay. Use `koto check -target` to recheck the compilation report against the current host and build inputs. [Host input identity](../compiler.md#evidence-and-trust-boundary)

Lean checks the parsed programs and their graphs. The Go frontend supplies the source-to-term translation. For every actual old run reaching an admitted address, the revised continuation is well typed in its live state. Joining that run to any revised suffix gives an execution of the original surface program with the complete reply history, including retries. Completed runs agree on the exact return. The same legal host events preserve resource, session and loan states. Conversely, if the host may supply either Boolean and deliver terminal reports for outstanding requests, unequal behaviors admit a finite distinguishing observation from a typed state with distinct owners and no already-retired owned resource. [Replacement and physical observation theorems](../Proof/EndpointBehavior.lean)

Two runs with the same polls and host events have the same remaining behavior even if they change workers at different times. If both end on one image with [distinct normalized rows](#instruction-count), they reach the same address. See the [execution proof](../Proof/LiveRevision.lean) and the [multiplayer lobby](../examples/lobby/README.md#revise-the-referee-during-a-round), where the referee changes while it still owes two decisions.
