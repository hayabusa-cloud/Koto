# Protocol Sources

| Source | Supported claim and Koto route |
|--------|-------------------------------|
| [RFC 9113 §5.2](https://www.rfc-editor.org/rfc/rfc9113.html#section-5.2), HTTP/2, June 2022 | DATA flow control at connection and stream scope; protocol state in `Σ`, credit/retention obligations in `Θ` and `Φ` |
| [RFC 6455 §§5.4–5.5](https://www.rfc-editor.org/rfc/rfc6455.html#section-5.4), WebSocket, December 2011 | Fragmentation and interleaved control frames; message observations in `Obs`, protocol progression in `Σ` |
| [RFC 3629 §4](https://datatracker.ietf.org/doc/html/rfc3629#section-4) and [RFC 6455 §5.6](https://datatracker.ietf.org/doc/html/rfc6455#section-5.6) | Scalar byte grammar and validation of a complete WebSocket text message across fragment boundaries |
| [RFC 9000 §2](https://www.rfc-editor.org/rfc/rfc9000.html#section-2), QUIC, May 2021 | Ordered byte streams without preserved STREAM-frame boundaries; explicit `Σ`/`Obs` map |
| [RFC 9221 §3](https://www.rfc-editor.org/rfc/rfc9221.html#section-3), QUIC DATAGRAM, March 2022 | Negotiated datagram support requires its own admitted protocol contract |

These standards supply protocol requirements. A particular model must name
the supported subset and host/peer premises before importing any result.

<a id="operations-reviewed"></a>

## Supported Go operations

The SHA-256 values identify the Go inputs to `koto refine`. Its Go syntax reader recognizes the specified control flow, integer widths, casts, array indexing and result labels of the selected routine. It translates the actual guards, constants or status results into a standalone Lean certificate. Lean checks the extracted decisions against the mathematical contracts over all inputs. The source reader and its interpretation of these Go operations are trusted. The file must be the one selected by a well-typed package build with the stated builtins, standard library bindings and distinct documented sentinels. [Protocol models](../Proof/ProtocolOperations.lean) · [Host observation model](../Proof/HostObservation.lean)

| Go source | Operation and assumption | SHA-256 |
|---|---|---|
| [HTTP/2 window example](../examples/protocol/window.go) | `(*FlowWindow).Consume` and `Update` under exclusive access. A zero-byte debit succeeds at every signed window size. Positive debits require enough credit. Updates use a signed 64-bit intermediate before narrowing. | `c2f44e3409ea3361bf2055acdc193d8a701312787a3eeef42034b8c8a9a0fbe9` |
| [WebSocket masking example](../examples/protocol/mask.go) | `MaskPayload` walks a whole frame payload with a four-byte key copied by value. A new call restarts its offset at zero. | `d6ab89030402a8743532e8c1ef3cfa536688efe3d9e29a4f935325102ebbda78` |
| [WebSocket text example](../examples/protocol/text.go) | `websocket-text` reads `(*utf8State).feed` and the data/control suffix of `(*Conn).parseHeader` after header decoding. The checked projection follows an open text message through its continuations and admitted Ping/Pong frames. | `bc9ff6d99299b8e4d359c08b62e28d2b24b139e5172d2157a09bd5233d3732a5` |
| `code.hybscloud.com/zqic`, `varint.go` | `VarintLen` returns the minimum width for an unsigned 64-bit value. The Go sentinel `-1` corresponds to `none`. QUIC also admits some longer encodings. | `77b3926cb81fef3573dc26236ba6b0fbd441a2c2d890f352c2e010bcc0083214` |
| `code.hybscloud.com/iox`, `semantics.go` | `Classify`, `IsWouldBlock` and `IsMore` assume each queried `errors.Is` returns. The caller supplies the count and retains the error for the failure payload. | `7f7a93be8167cff518fe0e46672ebf412e4e78969dc09d92e239248ee91fe2ca` |

An HTTP/2 settings change can leave a stream with negative credit. At a window of −10, debiting zero succeeds and leaves −10. Debiting one returns exhaustion and leaves −10. For nonnegative chunks, two successful debits have exactly the effect of a successful debit of their sum. Frame admission, flags and connection-level error handling belong to the caller. WebSocket defines the mask index relative to the frame payload. QUIC uses two leading bits to select one of four widths. [RFC 9113 §6.9](https://www.rfc-editor.org/rfc/rfc9113.html#section-6.9) · [RFC 6455 §5.3](https://www.rfc-editor.org/rfc/rfc6455.html#section-5.3) · [RFC 9000 §16](https://www.rfc-editor.org/rfc/rfc9000.html#section-16)

From the Koto repository, run the three bundled examples below. To check your own implementation, pass the corresponding Go source from your build. The HTTP/2 and WebSocket checks read the supported operations under any Go package name. Each command writes a certificate with a digest for every input file after Lean accepts the proof and audits its transitive axioms.

```sh
koto refine -o /tmp/http2.lean http2 examples/protocol/window.go
koto refine -o /tmp/mask.lean websocket examples/protocol/mask.go
koto refine -o /tmp/text.lean websocket-text examples/protocol/text.go
lake build Proof.Audit
lake env lean -DwarningAsError=true /tmp/mask.lean
```

For a text receiver, the checker resolves the continuation opcode at the Go comparison. Lean checks that the comparison selects exactly wire opcode zero and uses that decision when admitting data for an open message. If the opcode is declared in another file, pass that file from the same package build after the receiver, as in `koto refine -o text.lean websocket-text receiver.go opcodes.go`. [RFC 6455 §5.2](https://www.rfc-editor.org/rfc/rfc6455.html#section-5.2)

For the iox and QUIC operations, supply the source from the selected package revision.

```sh
koto refine -o /tmp/iox.lean iox /path/to/iox/semantics.go
koto refine -o /tmp/varint.lean quic /path/to/zqic/varint.go
```

For iox the certificate also fixes predicate order and short-circuiting. Repeating a sentinel query can be observable through a custom Go error. Wire proofs cover the named operations and their stated compositions.

In the text profile each byte range and outstanding count comes from the Go loop. Both quantity guards come from the reached header block. Its updated byte charge must survive the return from `parseHeader`. The checker rejects a `defer` in the receiver's own prelude because it can change that state on return. Helpers may use `defer` within their own calls. Header decoding and callbacks must preserve the open message between frame checks. The caller supplies valid decoded lengths, ordered unmasked data, correct positive limits and a live serialized receiver. A failed check ends the attempted message. Package state machines, packet I/O, scheduling and complete RFC conformance have separate obligations. [Text contract](../realization/network.md#continuing-an-open-text-message)
