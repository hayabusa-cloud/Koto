# Protocol Sources

| Source | Supported claim and Koto route |
|--------|-------------------------------|
| [RFC 9113 §5.2](https://www.rfc-editor.org/rfc/rfc9113.html#section-5.2), HTTP/2, June 2022 | DATA flow control at connection and stream scope; protocol state in `Σ`, credit/retention obligations in `Θ` and `Φ` |
| [RFC 6455 §§5.4–5.5](https://www.rfc-editor.org/rfc/rfc6455.html#section-5.4), WebSocket, December 2011 | Fragmentation and interleaved control frames; message observations in `Obs`, protocol progression in `Σ` |
| [RFC 3629 §4](https://datatracker.ietf.org/doc/html/rfc3629#section-4) and [RFC 6455 §5.6](https://datatracker.ietf.org/doc/html/rfc6455#section-5.6) | Scalar byte grammar and validation of a complete WebSocket text message across fragment boundaries |
| [RFC 9000 §2](https://www.rfc-editor.org/rfc/rfc9000.html#section-2), QUIC, May 2021 | Ordered byte streams without preserved STREAM-frame boundaries; explicit `Σ`/`Obs` map |
| [RFC 9000 §16](https://www.rfc-editor.org/rfc/rfc9000.html#section-16), QUIC variable-length integers | The two high bits of the first byte select the field width. The remaining bits encode the value in network byte order. |
| [RFC 9221 §3](https://www.rfc-editor.org/rfc/rfc9221.html#section-3), QUIC DATAGRAM, March 2022 | Negotiated datagram support requires its own admitted protocol contract |

These standards supply protocol requirements. A particular model must name
the supported subset and host/peer premises before importing any result.

<a id="operations-reviewed"></a>

## Supported Go operations

The SHA-256 values identify the Go inputs to `koto refine`. Its Go syntax reader recognizes the specified control flow, integer widths, casts, array indexing and result labels of the selected routine. It translates the actual guards, constants or status results into a standalone Lean certificate. Lean checks the extracted decisions against the mathematical contracts over all inputs. The source reader and its interpretation of these Go operations are trusted. Supply the files selected by a well-typed package build with the stated builtins, standard library bindings and distinct documented sentinels. [Protocol models](../Proof/ProtocolOperations.lean) · [Host observation model](../Proof/HostObservation.lean)

Koto resolves the HTTP/2 window limit, WebSocket mask and continuation opcode, and QUIC width thresholds at their point of use with the `gc` sizes for `go env GOARCH`. These certificates record the target beside the source digests. To check a 32-bit build from a 64-bit machine, for example, run `GOARCH=386 koto refine -o width.lean quic /path/to/zqic/varint.go`. The same source bytes can give different thresholds when an expression uses `uint`. [Go numeric types](https://go.dev/ref/spec#Numeric_types)

| Go source | Operation and assumption | SHA-256 |
|---|---|---|
| [HTTP/2 window example](../examples/protocol/window.go) | `(*FlowWindow).Consume` and `Update` under exclusive access. A zero-byte debit succeeds at every signed window size. Positive debits require enough credit. Updates use a signed 64-bit intermediate before narrowing. | `c2f44e3409ea3361bf2055acdc193d8a701312787a3eeef42034b8c8a9a0fbe9` |
| [WebSocket masking example](../examples/protocol/mask.go) | `MaskPayload` walks a whole frame payload with a four-byte key copied by value. A new call restarts its offset at zero. | `d6ab89030402a8743532e8c1ef3cfa536688efe3d9e29a4f935325102ebbda78` |
| [WebSocket text example](../examples/protocol/text.go) | `websocket-text` reads `(*utf8State).feed` and the data/control suffix of `(*Conn).parseHeader` after header decoding. The checked projection follows an open text message through its continuations and admitted Ping/Pong frames. | `bc9ff6d99299b8e4d359c08b62e28d2b24b139e5172d2157a09bd5233d3732a5` |
| `code.hybscloud.com/zqic`, `varint.go` | `VarintLen` returns the smallest legal width or `-1` if the value exceeds 62 bits. On a stable slice, `ConsumeVarint` reads the value and declared width. `consumeVarintBytes` borrows the payload and advances past the entire field. Both consume zero bytes on incomplete input. | `13d26e500dd3a83d16446d0dc025d4961a44c48666583c3c63934cf6b4ce77b0` |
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
koto refine -o /tmp/consume.lean quic-varint-decode /path/to/zqic/varint.go
koto refine -o /tmp/field.lean quic-byte-field /path/to/zqic/varint.go
```

For example, the byte `40` (hex) starts a two-byte integer. The decoder returns `(0, 0)`, so the caller keeps the byte. With `40 01 ff`, it returns `(1, 2)`, leaving `ff` for the next field. The certificate covers every input and every trailing suffix. A QUIC Frame Type must use the shortest encoding. A receiver may treat a longer Frame Type as a protocol violation. [RFC 9000 §12.4](https://www.rfc-editor.org/rfc/rfc9000.html#section-12.4)

For a length-prefixed field, `40 01 78 ff` yields a one-byte slice containing `78`. Its capacity is one, the consumed count is three, and `ff` stays with the next parser. With `40 00`, the helper succeeds with a nonnil empty slice and consumes two bytes. With `40 01` alone, the payload is missing, so it returns nil and consumes zero. The returned slice shares the input's backing array. The caller must keep that storage valid while using the slice. [Go slice expressions](https://go.dev/ref/spec#Slice_expressions)

A Lean client can import all three QUIC certificates together. In `Koto.Protocol.QUIC`, combine `ConsumeVarint.source_refines` with `consume_field` to advance past an integer. The `quic-byte-field` command checks the helper and its integer decoder in the same Go file. Combine `ConsumeVarintBytes.source_refines` with `borrowBytes_complete` to predict the returned slice for any trailing suffix. Use `borrowBytes_partition` to recover the prefix, payload and remaining bytes from a successful read. The integer bounds use the predeclared Go types and the maximum representable slice length.

When the next read starts at the returned count, `borrowBytes_consecutive` places the first slice's capacity boundary at or before the second payload. Both consumed counts together fit within the original input.

For iox the certificate also fixes predicate order and short-circuiting. Repeating a sentinel query can be observable through a custom Go error. Wire proofs cover the named operations and their stated compositions.

In the text profile each byte range and outstanding count comes from the Go loop. Both quantity guards come from the reached header block. Its updated byte charge must survive the return from `parseHeader`. The checker rejects a `defer` in the receiver's own prelude because it can change that state on return. Helpers may use `defer` within their own calls. Header decoding and callbacks must preserve the open message between frame checks. The caller supplies valid decoded lengths, ordered unmasked data, correct positive limits and a live serialized receiver. A failed check ends the attempted message. Package state machines, packet I/O, scheduling and complete RFC conformance have separate obligations. [Text contract](../realization/network.md#continuing-an-open-text-message)

### Moving a partly read QUIC integer

Suppose two receivers hold different byte buffers. To compare their next integer read on **every** future suffix, compare the current value and consumed width, then repeat on copies with `01 02 03 04 05 06 07` appended. If both results agree in both comparisons, every future return agrees. Seven bytes are necessary in the worst case. The prefixes `c0` and `c1` both keep returning `(0, 0)` through six more bytes. A Lean client of the decoder certificate can run `equivalentPrefixes ConsumeVarint.extracted p q` and apply `equivalentPrefixes_exact ConsumeVarint.source_refines p q`. [Proof and executable check](../Proof/QUICPrefix.lean)

When both sides know the read is pending and the successor has no prior bytes, **55 bits** are necessary and sufficient for a fixed-width checkpoint. A seven-byte pending prefix has 54 free bits because its first two bits must announce an eight-byte integer. The empty prefix also needs a distinct code. `prefixCode` fits every pending prefix into 55 bits, and `restorePrefix` recovers the exact bytes. With byte-aligned storage the field takes seven octets. Framing, physical ownership and transfer costs belong to the host. [Checkpoint bounds and inverse](../Proof/QUICPrefix.lean)

An application can derive a smaller checkpoint from its legal inputs. Give both receivers the same table of distinct reachable pending prefixes. An index into the table restores the original bytes. Every two entries have a distinguishing future, so a table with `n` entries requires exactly `n` possible messages. For example, if the only legal first bytes of a two-byte field are `40` and `41`, a pending receiver holds one of `[]`, `[40]`, or `[41]`. Two fixed bits suffice, and one bit cannot distinguish all three. [Vocabulary theorem](../Proof/QUICPrefix.lean)

The next parser can see more. For example, `40 01 01` and `40 01 02` agree on the first integer for every suffix, but leave different bytes for the second read. If a successful read hands the unread suffix to an arbitrary continuation, the seven-byte experiment distinguishes **every different input buffer**. [Composition theorem](../Proof/QUICPrefix.lean)

A multiplayer ballot can use a smaller contract. Suppose the game reads just the low bit as the vote and passes every unread byte to the next parser. A replacement receiver needs exactly **three bits** at an arbitrary pending cut. Zero means the first byte has yet to arrive. The other seven states count the bytes still needed. Once the last byte arrives, its low bit gives the vote. For example, `80 00 40` and `c0 00 00 00 40 00 00` both need one more byte. Appending `01 0e` yields a yes vote and leaves `0e` for the next parser in both cases. On a short chunk, update the count with `advance`. The next worker can discard the chunk and use that count to continue. The proof covers every future suffix and shows that all eight states can be distinguished. [Executable ballot example and proof](../examples/protocol/vote.lean)

### Reading the ballot with one byte of credit

Suppose the sender can deliver one stream byte and gets more credit only as the receiver consumes bytes. The first byte `c0` announces an eight-byte integer. A reader that waits for the full integer consumes zero bytes, so the other seven cannot arrive under this policy. The ballot reader can consume `c0` immediately and remember seven. Each subsequent nonempty read then advances the cursor. On the last byte the reader returns the vote and stops before the next field. QUIC lets the receiver choose when to advertise credit. [RFC 9000 §4.2](https://www.rfc-editor.org/rfc/rfc9000.html#section-4.2)

`VoteCursor.Step(first, second)` takes two consecutive borrowed spans from the stream owner. Call `Consume(step.Used)` on that owner. Once it succeeds, pass `step.Next` to the worker handling the next read. When `step.Ready` is true, `step.Yes` is the vote and the owner's cursor is at the next field. For example, after consuming `c0`, a read of `00 00 00 | 00 00 00 01 0e` consumes seven bytes across the two spans, returns yes and leaves `0e`. The host handles end-of-stream and reset. [Go example](../examples/protocol/vote.go) · [Fragment and span tests](../examples/protocol/vote_test.go)

Lean proves that every partition of the stream gives the same vote and unread bytes as decoding the whole integer. With lengths and indexed access available, **two octet inspections suffice for the entire field**, even across worker changes. The first octet selects the width and the last determines the vote. A one-byte field needs one inspection. One inspection cannot suffice in the worst case even when eight bytes are available and the caller asks only for the vote and the length left over. The bound counts application payload inspections. [Reader, cost model and lower bound](../examples/protocol/vote.lean)
