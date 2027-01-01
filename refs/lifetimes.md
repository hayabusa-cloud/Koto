# Request Lifetime Sources

The request ledger distinguishes an operation's result from the terminal completion that ends its loan. These liburing manuals specify which events a host must observe. [Ledger model](../realization/lifetime.md)

- [Cancellation](https://man7.org/linux/man-pages/man3/io_uring_prep_cancel.3.html): cancellation is a separate request; completion of the target must still be accounted for, including the `EALREADY` case.
- [Multishot requests](https://man7.org/linux/man-pages/man7/io_uring_multishot.7.html): the final CQE lacks `IORING_CQE_F_MORE`; intermediate results do not establish termination.
- [Zero-copy send](https://man7.org/linux/man-pages/man3/io_uring_prep_send_zc.3.html): a result CQE with `MORE` promises a later notification that permits reuse of send memory.

The host mapping uses `stream_backend.go` and `runtime.go` from `urex v0.3.0`, the release pinned by the framed example. Each implementation must satisfy the mapped operations' contracts. The ledger proofs depend only on Koto's Lean definitions. [Host mapping](../realization/lifetime.md#urex-correspondence) · [Example dependencies](../examples/framed/go.mod)

## Stream completion refinement

For stream completions, `koto refine` reads four Go files selected by the Linux build. It checks the wrapper on the copied extended CQE, extracts the flag predicate and constant, and translates the publication, route deletion and retirement calls in both stream-backend branches. Lean checks the predicate for every 32-bit flag word against bit 1 in the Linux UAPI. The source extractor and its interpretation of the selected Go syntax remain trusted. [Linux 6.18 UAPI](https://github.com/torvalds/linux/blob/v6.18/include/uapi/linux/io_uring.h) · [liburing multishot manual](https://github.com/axboe/liburing/blob/master/man/io_uring_multishot.7)

The input digests below identify `urex v0.3.0` and `uring v0.1.5`. The mask in the flag test must resolve to a constant declared in the supplied Linux constants file. Koto evaluates it for the architecture selected by `go env GOARCH` and records that target with the digests.

| Input in command order | Source SHA-256 |
|---|---|
| `urex/stream_backend.go` | `a85bd99f142eb996b6f3e899a81b89f9429c4a65c362e8f808c8ee009f983353` |
| `uring/cqe_extended_unix.go` | `baf32e5017ceb0723246dfe66e806d7107a5d287b187e576437f86222f430dab` |
| `uring/cqe_flags_unix.go` | `95a595f656fc543923cbf41b9cefcb7f5b160528f8bd6ce2971e23beefd87527` |
| `uring/io_uring_linux.go` | `1ba89e82740d58894066b9c22e07b80deaa5802f79f3cc0e3562354956a3b156` |
| `urex/backend.go` (optional fifth input) | `ecea5bf8702dd1541317a50711f9a7c6b330469213d7e2b230669317a57287b1` |

From the Koto root on Linux, ask Go for the package directories selected by the [framed example](../examples/framed/go.mod). This works with both the module cache and a local `vendor` directory. The fifth input adds the [control references](#when-storage-can-return) to the same certificate. Omit `"$urex/backend.go"` to check the stream alone.

```sh
export GOWORK=off
urex=$(go -C examples/framed list -f '{{.Dir}}' code.hybscloud.com/urex)
uring=$(go -C examples/framed list -f '{{.Dir}}' code.hybscloud.com/uring)
work=$(mktemp -d)
koto refine -o "$work/stream.lean" urex \
  "$urex/stream_backend.go" "$uring/cqe_extended_unix.go" \
  "$uring/cqe_flags_unix.go" "$uring/io_uring_linux.go" "$urex/backend.go"
lake build Proof.Audit
lake env lean -DwarningAsError=true "$work/stream.lean"
```

For a stream CQE, the lookup uses its token. A hit passes that token and the stored generation to publication. A terminal CQE removes the route and passes the CQE to retirement even when lookup missed. An intermediate CQE retains the request's loan. A control retires on its own terminal CQE. The four-file certificate also supports an interface where lookup returns a complete route ID and retirement takes the extended context. The proof assumes immutable CQE fields, a correctly correlated token and generation, serialized backend access and the contracts of the called primitives. [Call operands and ledger refinement](../Proof/StreamRetirement.lean)

### When storage can return

The reader checks how `backend.go` retains, releases, retires and returns contexts. It also checks the route ID in each published completion and how the cancellation observer accesses the route table. When extracting the counter operations and guards, Koto checks both supplied `urex` files to ensure that `pending` has Go's signed `int` type and `len(b.controlTargets)` uses the built-in `len`. The two's-complement counter proof uses the maximum value of the host's `int`.

Consider one incarnation of a token. Each accepted tracked control adds one incoming reference and its terminal delivery removes one. A target that finishes with outstanding references stays in the table with its actual context. When that count reaches zero, the saved context is handed back. A control that is also a target discharges its outgoing reference first. Lean proves the returned context and its unique hand-back for every admitted order. If outstanding controls can complete individually, an observer can distinguish any two positive counts by delivering as many completions as the smaller count. At equal counts, delivering all the completions distinguishes different saved contexts.

The host supplies a serialized history for the same physical token through hand-back, a marked control's matching registration, representable admitted counts, and each CQE's identity and terminality. The observation ends when the backend resets the reserved slot or passes the context to the pool. Kernel delivery, future token reuse and the pool's implementation have their own contracts. [Custody and distinguishing prefixes](../Proof/ControlCustody.lean)

### Identity after the poll

The target and its cancellation have separate CQEs and may complete in either order. Multishot requests can publish several intermediate results before a terminal. These contracts determine what the capture producer must record. [liburing cancellation overview](https://man7.org/linux/man-pages/man7/io_uring_cancelation.7.html) · [liburing multishot overview](https://man7.org/linux/man-pages/man7/io_uring_multishot.7.html)

In `urex v0.3.0`, `Backend.completionFromCQE` copies the token before calling `retirePolledContext`. The returned one-shot completion carries that token by value. In `takt v0.3.2`, `Loop.step` matches pending requests across the batch before resuming callbacks (`loop.go` SHA-256 `e25c1fa274d97c6caa9fd5b46dc423950fcab7e16bb0af0165e5d5b0937a7b0e`). The batch theorem formalizes the consequences of this ordering for request identity. Its assumptions include faithful physical capture and serialized admissions. [Batch theorem](../Proof/CompletionBatch.lean) · [Input and certificate](../realization/execution.md#copied-completion-batches)
