# A framed send with a pending release

A TCP peer can read an entire frame while the sender’s buffer is still on loan. If the release blocks, the next poll retries the release without sending the frame again.

[Koto endpoint](send.koto) · [Go host](host.go)

The endpoint sends `true`, closes the output, and releases `payload`. The send commits when `Framed.TrySend` accepts the frame and hands the host a receipt. Closing the output prevents further sends. At `release payload`, the host calls `Receipt.Return`. Once that call succeeds, the endpoint returns `true`.

## What to retry

When a poll returns `ErrWouldBlock`, the [generated sender](send_koto.go) stays at the current instruction. The two [loopback tests](send_test.go) show why the instruction matters.

| Where the sender blocks | What the host keeps | What the next poll retries |
|---|---|---|
| `send true` while the only record is occupied | The previous frame’s receipt | Sending `true` |
| `release payload` while the final byte is on loan | The accepted frame’s receipt | Returning that receipt |

In `TestFramedReceiptReuse`, the host first sends `false`. Even after that frame settles, its receipt holds the only record slot. The generated sender tries to send `true` and blocks. Once the host returns the old receipt, the retry succeeds. The new frame uses the same slot with a different generation. The test waits until the new receipt can be returned, then checks that a copy of the old receipt can neither observe nor release the new frame.

In `TestFramedSend`, the host encodes `true` as 8,193 identical bytes so the last byte occupies a block of its own. The peer reads the entire frame after the I/O owner has processed completions for the header and the first 8,192 payload bytes. Stopping the send at that point gives `Done=true`, `Released=false`, and `Written=8192`. A [successor process](owner_test.go) asks the original owner to poll the pending release. That owner keeps the machine, host, and bytes until the final completion. Once settled, the receipt records `Written=8193` and can be returned once. The test also runs the same schedule with the send allowed to drain.

## Hand off a pending release

A new worker can take over immediately if it keeps access to the original host. Moving to a fresh host requires two things. The send must settle, and the source must return its receipt. The test tries the move before each condition is met. Each refusal leaves the current worker able to continue. After both conditions hold, the finished machine can be polled on an empty host. [Handoff test](send_test.go)

The [three-way verdict](testdata/port/verdict.koto) separates acquisition from publication. Its [host](testdata/port/payload.go) retains a sealed record on a refused send and uses the same native receipt for release. Run `sh examples/framed/port.sh` from the Koto root with the same runtime setup to exercise both handoff schedules. [Protocol semantics](../../realization/ports.md)

## Run

This example uses urex v0.2.5 on Linux 6.18+ with io_uring and loopback TCP. Use Go 1.27+ and Koto's pinned Lean version. Atomix Go is optional. [urex release](https://github.com/hayabusa-cloud/urex/releases/tag/v0.2.5)

Run these commands from this directory with `koto` on your path. Let Go resolve the dependencies before Koto checks the host. If you have vendored the module, Go uses that copy and both sender tests can run offline.

```sh
export GOWORK=off
go list -deps . > /dev/null
```

The [saved evidence](send_koto.go.json) targets Linux/amd64. On another supported Linux architecture, [regenerate the sender](#regenerate-the-sender) for that target first. Otherwise, verify the checked-in files directly. Verification leaves them unchanged.

```sh
koto verify -binding host.json -host . -target send_koto.go send.koto
go test -race -count=1 -v .
```

The tests run the generated and handwritten senders against real receipts. They compare machine sizes, check the bytes read by the peer and count allocations while `Receipt.Return` reports `ErrWouldBlock`. The allocation measurement covers the pending release alone. Socket setup, submission, scheduling and latency have separate costs.

### Regenerate the sender

After changing the endpoint, host or Go target, check `go env GOOS GOARCH`. Run the following command to replace the generated Go, Lean certificate and evidence report, then repeat the [verification and tests](#run).

```sh
koto compile -binding host.json -host . -o send_koto.go send.koto
```

## Check the receipt proof

Download the `framed-receipt-proof` artifact from a [CI run](https://github.com/hayabusa-cloud/Koto/actions/workflows/ci.yml) and extract `Receipt.export`. From the Koto checkout for that run, use the pinned Lean toolchain on a system that supports Lake's sandbox.

```sh
lake check --from-export /path/to/Receipt.export --paranoid
```

The checkers replay the exported theorems. These include the conditions under which a release consumes the buffer claim and debits the reservation exactly once. Replaying the export needs only the Lean toolchain and its sandbox. To check how the theorems correspond to the sender and the runtime source, rebuild the export.

### Rebuild the export from source

The proof uses a separate Go module, `tools/verify`, from the full urex source tree. From `examples/framed`, fetch the tag selected by the example and run the proof. The initial `koto verify` allows eight minutes for host and proof checking. Set `KOTO_PROOF_TIMEOUT` to change that deadline for a cold build.

```sh
tag=$(GOWORK=off go list -m -f '{{.Version}}' code.hybscloud.com/urex)
src=$(mktemp -d)
curl -fsSL "https://github.com/hayabusa-cloud/urex/archive/refs/tags/$tag.tar.gz" |
  tar -xz -C "$src" --strip-components=1
sh proof.sh "$src"
```

If you already have a checkout or an extracted source archive for that tag, pass its directory to `proof.sh`. With Go dependencies cached or vendored, the script runs offline. It runs `koto verify`, reads the host and provider files selected by Go (including editor overlays), and checks the two Lean models against their [pinned checksums](testdata/urex-proofs.sha256). It prints the path to the new `Receipt.export` for replay.

If the send is refused, the sender stays at the send instruction and keeps its previous receipt. On acceptance, the host stores the receipt for the sealed record it submitted. Lean follows that identity through close to the generated release instruction. A successful lookup at admission establishes the slot bounds for later polls. If the slot now holds a different generation, the poll returns closed and leaves the release instruction in place. If the matching record is done and its storage is released, returning its receipt consumes the source buffer claim. For a live reservation, the seven charged amounts are debited exactly once. [Sender proof](receipt.lean) · [urex receipt model](https://github.com/hayabusa-cloud/urex/blob/v0.2.5/proofs/Urex/Receipt.lean)

A worker may hand off the sender after any finite number of unsuccessful polls. Each poll preserves the suspended machine and selects no receipt for reclamation. The first poll that finds the accepted generation done and released consumes the buffer claim and finishes the sender. A successor that promises the same replies must be able to tell when that last loan settles, even if the send already reports `Done` in both states. [Handoff and first-return proofs](receipt.lean)

The proof trusts the Go source recognizers. It assumes the same provisioned layout at admission and at each attempted poll, and one serialized owner of the machine and host across handoff. The TCP test observes the peer and the receipt under that ownership discipline. A worker on another host must retain access to the original I/O owner until settlement. Koto can check a proposed move that gives up that access against the terminal reports at the cut. [Worker grants](../../realization/execution.md#worker-retries-at-a-surviving-custodian)
