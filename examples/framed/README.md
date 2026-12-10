# A framed send with a pending release

[The source](send.koto) sends a Boolean, closes output and releases one buffer. The [Go host](host.go) represents the Boolean as 8,193 equal bytes so the final byte has its own provider block. The send commits when `Framed.TrySend` accepts the sealed record. Closing output disallows another record. The release calls `Return` on the receipt from that acceptance. Source success means the caller has discharged its claim. The send result and peer bytes are observed separately.

On loopback TCP the peer can already have read the last byte while the owner has dispatched only the header and the first 8,192 payload bytes. Stopping at this cut gives `Done=true`, `Released=false` and `Written=8192`. The successor takes the suspended machine and its host together. Its release polls preserve both until the final target completion. After settlement, `Written=8193`, the receipt can be returned once, and its old alias reads closed. The test also runs an uninterrupted drain on the same schedule. [Generated and handwritten executions](send_test.go)

## Run

This example uses urex v0.1.1 on Linux 6.18+ with io_uring and loopback TCP. Use the Go 1.27+ Atomix toolchain and Koto's pinned Lean version. [urex release](https://github.com/hayabusa-cloud/urex/releases/tag/v0.1.1)

Run these commands from this directory with `koto` on your path.

```sh
export GOWORK=off
go mod download
koto compile -binding host.json -host . -o send_koto.go send.koto
koto verify -binding host.json -host . -target send_koto.go send.koto
go test -race -count=1 -v .
```

Both plans attempt the same operations against real receipts. The checks count Go allocations during the live, refused release, compare machine sizes and read the entire frame from the peer. The tests measure this polling path. Socket setup, submission, scheduling and latency have separate costs.

## Check the receipt proof

The receipt proof uses a separate Go module, `tools/verify`, from the full urex source tree. From this directory, fetch the tag selected by the example and run the proof.

```sh
tag=$(GOWORK=off go list -m -f '{{.Version}}' code.hybscloud.com/urex)
src=$(mktemp -d)
curl -fsSL "https://github.com/hayabusa-cloud/urex/archive/refs/tags/$tag.tar.gz" |
  tar -xz -C "$src" --strip-components=1
sh proof.sh "$src"
```

If you already have a checkout or an extracted source archive for that tag, pass its directory to `proof.sh`. With Go dependencies cached or vendored, the script runs offline. It runs `koto verify`, reads the host and provider files selected by Go (including editor overlays), and checks the two Lean models against their [pinned checksums](testdata/urex-proofs.sha256).

If the send is refused, the sender stays at the send instruction and keeps its previous receipt. On acceptance, the host stores the receipt for the sealed record it submitted. Lean follows that identity through close to the generated release instruction. A successful lookup at admission establishes the slot bounds for later polls. If the slot now holds a different generation, the poll returns closed and leaves the release instruction in place. If the matching record is done and its storage is released, returning its receipt consumes the source buffer claim. For a live reservation, the seven charged amounts are debited exactly once. [Sender proof](receipt.lean) · [urex receipt model](https://github.com/hayabusa-cloud/urex/blob/v0.1.1/proofs/Urex/Receipt.lean)

The proof trusts the Go source recognizers. It assumes a physical heap with the same provisioned layout at both observations and one serialized owner of the machine and host across handoff. The TCP test observes the peer and the receipt under that ownership discipline. The script prints the path to `Receipt.export`. On a system supporting Lake's sandbox, run this from the Koto root to replay it with independent kernels.

```sh
lake check --from-export /path/to/Receipt.export --paranoid
```
