# Echo a Boolean

The host reports `true` on the first poll and `false` on the second. Only the second poll completes the receive. The endpoint echoes `false`, closes its session, releases its buffer, and returns `false`.

[Echo source](echo.koto) · [Go host](host.go) · [Trace](trace.json) · [Switch workers during close](#switch-on-a-live-connection)

## Replay the receive

From the repository root, use the pinned Lean toolchain to replay the recorded polls.

```bash
GOWORK=off go run ./cmd/koto trace \
  -events examples/branching/trace.json examples/branching/echo.koto
```

Look for `execution.returned.Bool` in the [report](../../tooling.md#reading-a-trace). It is `false`. In the [trace](trace.json), the first poll reports `wouldBlock`, so its `true` is a placeholder. The next poll reports `ok` and selects the branch to run.

Now follow request 7. It still borrows the buffer after reporting a result, after the host asks to cancel it, and after the first completion. [Replay the last three events](../../intake.md#follow-a-buffer-through-an-exchange) to see why the endpoint can release the buffer only after the final completion.

## Inspect the remaining source

Pause the replay after event 8. The endpoint has closed its session, but request 7 still borrows `payload`. Two statements remain.

```text
release payload;
return reply;
```

Could the endpoint return a constant here? Use `jq` to take the first eight events and put only the proposed statements in a new file. Run these commands from the repository root.

```sh
out=$(mktemp -d)
echo_dir=examples/branching
jq '.events |= .[:8]' "$echo_dir/trace.json" > "$out/pause.json"
printf 'release payload;\nreturn true;\n' > "$out/changed.koto"
GOWORK=off go run ./cmd/koto trace -events "$out/pause.json" \
  -edit "$out/changed.koto" -proof "$out/Echo.lean" "$echo_dir/echo.koto" > "$out/report.json"
jq '.edit' "$out/report.json"
```

Koto confirms the recorded events and rejects the edit. Both versions release the same buffer and return a Boolean, but the recorded receive bound `reply` to `false`.

```json
{
  "accepted": false,
  "reason": "behavior",
  "events": [
    {"kind": "cqe", "token": 7, "generation": 1, "more": false},
    {"kind": "poll", "action": {"release": "payload"}, "control": "ok", "progress": 0}
  ],
  "original": {"return": false},
  "proposed": {"return": true}
}
```

The two events show the [shortest way to see the difference](../../realization/specialization.md#explain-a-changed-behavior). First a terminal completion ends the loan. Then the host can release the buffer and observe the different returns. These are possible future events. The host still needs the actual completion before it can release `payload`.

Try two more proposals at the same pause.

```sh
printf 'return false;\n' > "$out/skip.koto"
printf 'release payload;\nreturn false;\n' > "$out/keep.koto"
for body in skip keep; do
  GOWORK=off go run ./cmd/koto trace -events "$out/pause.json" \
    -edit "$out/$body.koto" "$echo_dir/echo.koto" > "$out/$body.json"
  jq -c '.edit' "$out/$body.json"
done
```

The first proposal gets the value right but leaves `payload` owned. The report shows `reason: "contract"`. The second preserves both obligations and returns `{"accepted":true}`. That decision applies to this pause. Another receive could have delivered `true`. None of these checks changes the running worker.

### Replay the saved edit

The proof records the [local bindings](../../realization/specialization.md#recover-a-local-context) and the exact proposal bytes. In the same shell, ask Lean to replay the first decision with `changed.koto`. Save the result in a fresh file and compare it with the original report.

```sh
lake build Proof.Audit
lake env lean --run "$out/Echo.lean" "$out/changed.koto" "$out/replayed.json"
jq -e --slurpfile report "$out/report.json" \
  '.edit.accepted == false and .edit == $report[0].edit' "$out/replayed.json"
```

The comparison prints `true`. Lean reproduced the refusal, including the two events that expose the different return values. To see the decision again, omit `"$out/replayed.json"` from the Lean command. Replay leaves existing files untouched.

To inspect the saved value, append `#eval Koto.BranchTraceCertificate.checkpoint.env` to a copy of the proof. The only binding is `reply`, with value `false`.

## Compile both branches

The compiler builds an instruction graph for both possible replies. [Specialization](../../realization/branching.md) allows up to 4,096 distinct nodes in this graph. To exercise both branches, generate and verify the Go code for the in-memory host, then run the tests.

```bash
GOWORK=off go run ./cmd/koto check -json examples/branching/echo.koto
GOWORK=off go run ./cmd/koto compile \
  -binding examples/branching/host.json -host examples/branching \
  -o examples/branching/echo_koto.go examples/branching/echo.koto
GOWORK=off go run ./cmd/koto check \
  -binding examples/branching/host.json -host examples/branching \
  -target examples/branching/echo_koto.go examples/branching/echo.koto
GOWORK=off go test ./examples/branching
```

The generated Go machine records the branch in its program counter. For either Boolean reply, the Lean certificate checks that the graph produced from the source offers the same actions and returns the same value. The evidence record lists the inputs and assumptions. [Generated Go](echo_koto.go) · [Certificate](echo_koto.go.proof.lean) · [Evidence record](echo_koto.go.json)

The tests compare each poll with a handwritten implementation. They cover a completed receive of each Boolean, a pending receive with nonzero progress and an invalid placeholder, and another poll after return. The allocation test measures zero heap allocations for both paths. The four-action exchange has a separate test that compares compiled instructions. [Handwritten echo](direct.go) · [Object-code comparison](../compiler/README.md#reproduce-cost-checks)

## Portable image

The [echo graph](echo.kir) and its [Lean companion](echo.kir.proof.lean) can be checked away from the source and host. The graph branches at the committed receive and returns the exact reply. [Replay commands and format](../../realization/endpoint-ir.md)

### Change workers during a retry

Suppose a blocked receive carries `true` as a placeholder. The next poll succeeds with `false`. The endpoint must echo `false`, even if the send pauses and a different worker retries it. The owner still has to wait for the final completion before releasing the buffer.

The [Lean example](Named.lean) imports the generated certificate and checks all four combinations of the sent bit and the completion's `more` flag. Only sending `false` and observing a terminal completion permits the full history. The replacement returns `false` at address 1. Six polls, including two retries, take six dispatch reads in the array model. The two owner events require no worker reads.

Run these commands from the repository root to [check the correspondence](../../realization/specialization.md#named-actions-across-worker-changes).

```sh
lake build Proof
lake env lean -DwarningAsError=true -o .lake/build/lib/lean/EchoCertificate.olean examples/branching/echo.kir.proof.lean
lake env lean -DwarningAsError=true examples/branching/Named.lean
```

### Share a close

The [vote endpoint](vote.koto) also sends the received Boolean back, then returns `()`. Once the send succeeds, both branches can share a single close. The [Lean example](layout.lean) constructs a minimum table and proves why the shared address alone cannot recover which branch reached it.

```sh
lake build Proof.Audit
lake env lean -DwarningAsError=true examples/branching/layout.lean
```

### Keep the exact destination

The compact vote endpoint closes at address 3. A [second layout](vote-split.kir) keeps separate closes at 2 and 5. If a host needs the address that the second layout would have reached on the same vote, it can keep one extra bit from the first poll.

From the repository root, compile both layouts and run the [WebAssembly driver](history.mjs) with Node.js.

```sh
out=$(mktemp -d)
src=examples/branching
koto compile -o "$out/old.wasm" "$src/vote.koto"
koto compile -o "$out/new.wasm" "$src/vote-split.kir"
koto relocate -history -o "$out/history.json" "$src/vote.koto" "$src/vote-split.kir"
koto relocate -history -check -o "$out/history.json" "$src/vote.koto" "$src/vote-split.kir"
node "$src/history.mjs" "$out/old.wasm" "$out/new.wasm" "$out/history.json"
```

The driver checks all seven reachable cells against a second machine running on the same polls. At the shared close, tag 0 selects address 2 and tag 1 selects address 5. A retry keeps the tag, even if the placeholder bit changes. [How to update the tag](../../realization/endpoint-ir.md#recover-the-exact-destination)

### Switch on a live connection

Suppose the endpoint has echoed `false` and is waiting for the peer to close the connection. Can a new worker finish the exchange? Both candidates offer `close` followed by `release`. Only one will return the `false` the caller expects.

Run the [loopback example](relocate.mjs) from the repository root with Node.js 24 and `koto` on your path.

```sh
node examples/branching/relocate.mjs
```

The script compiles the [original echo](echo.kir) to TypeScript and two replacements to WebAssembly. For each pair of images, `koto relocate` derives a [resume table](../../realization/endpoint-ir.md#resume-in-another-layout). The script prints the directory containing the generated code, tables and proofs.

While the peer holds its half of the TCP connection open, the host looks up the current TypeScript instruction address. A number gives the WebAssembly address to resume at. A `null` entry keeps the original worker and address.

| Value received | TypeScript close | [Reordered addresses](echo-relocated.kir) | [Always return true](echo-revised.kir) |
| --- | ---: | --- | --- |
| `true` | 2 | Switch to 7 | Switch to 7 |
| `false` | 6 | Switch to 3 | Stay at 6 |

In all four runs the host keeps the same socket and buffer. Once the peer sends its FIN, the active worker finishes the pending close, releases the buffer and returns the original Boolean.
