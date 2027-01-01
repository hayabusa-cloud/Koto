# Protocol Sources

| Source | Supported claim and Koto route |
|--------|-------------------------------|
| [RFC 9113 §5.2](https://www.rfc-editor.org/rfc/rfc9113.html#section-5.2), HTTP/2, June 2022 | DATA flow control at connection and stream scope; protocol state in `Σ`, credit/retention obligations in `Θ` and `Φ` |
| [RFC 6455 §§5.4–5.5](https://www.rfc-editor.org/rfc/rfc6455.html#section-5.4), WebSocket, December 2011 | Fragmentation and interleaved control frames; message observations in `Obs`, protocol progression in `Σ` |
| [RFC 3629 §4](https://datatracker.ietf.org/doc/html/rfc3629#section-4) and [RFC 6455 §5.6](https://datatracker.ietf.org/doc/html/rfc6455#section-5.6) | Scalar byte grammar and validation of a complete WebSocket text message across fragment boundaries |
| [RFC 9000 §2](https://www.rfc-editor.org/rfc/rfc9000.html#section-2), QUIC, May 2021 | Ordered byte streams without preserved STREAM-frame boundaries; explicit `Σ`/`Obs` map |
| [RFC 9000 §16](https://www.rfc-editor.org/rfc/rfc9000.html#section-16), QUIC variable-length integers | The two high bits of the first byte select the field width. The remaining bits encode the value in network byte order. |
| [RFC 9221 §3](https://www.rfc-editor.org/rfc/rfc9221.html#section-3), QUIC DATAGRAM, March 2022 | Negotiated datagram support requires its own admitted protocol contract |

These standards supply protocol requirements. A particular model must name the supported subset and host/peer premises before importing any result.

<a id="operations-reviewed"></a>

## Supported Go operations

The SHA-256 values identify the Go inputs to `koto refine`. Its Go syntax reader recognizes the specified control flow, integer widths, casts, array indexing and result labels of the selected routine. It translates the actual guards, constants or status results into a standalone Lean certificate. Lean checks the extracted decisions against the mathematical contracts over all inputs. The source reader and its interpretation of these Go operations are trusted. Supply the files selected by a well-typed package build with the stated builtins, standard library bindings and distinct documented sentinels. [Protocol models](../Proof/ProtocolOperations.lean) · [Host observation model](../Proof/HostObservation.lean)

The reader checks the meaning of predeclared names in the supplied files. For example, `koto refine iox` rejects `const iota = 0` because it would give all four outcomes the same value. The QUIC width proof requires an unsigned input, so `type uint64 = int64` changes the contract even if the signature still reads `VarintLen(v uint64) int`. The diagnostic points to the use and the conflicting declaration. WebSocket masks and QUIC ballot readers can use `type byte = uint8` because the two names denote the same Go type.

Koto resolves the HTTP/2 window limit, WebSocket mask and continuation opcode, and QUIC width thresholds at their point of use with the `gc` sizes for `go env GOARCH`. These certificates record the target beside the source digests. To check a 32-bit build from a 64-bit machine, for example, run `GOARCH=386 koto refine -o width.lean quic /path/to/zqic/varint.go`. The same source bytes can give different thresholds when an expression uses `uint`. [Go numeric types](https://go.dev/ref/spec#Numeric_types)

The supplied files must determine each extracted constant. For example, `len([...]byte{0, 1, 2, last}) - 1` is 3 for any byte value of `last`. In `[...]byte{0, 1, 2, last: 3}`, `last` is an index and determines the array length. Koto follows the array bound through variable and type declarations and reports the location of any unresolved index. A function call or channel receive inside a literal can make `len` or `cap` evaluate the operand at run time.

| Go source | Operation and assumption | SHA-256 |
|---|---|---|
| [HTTP/2 window example](../examples/protocol/window.go) | `(*FlowWindow).Consume` and `Update` under exclusive access. A zero-byte debit succeeds at every signed window size. Positive debits require enough credit. Updates use a signed 64-bit intermediate before narrowing. | `c2f44e3409ea3361bf2055acdc193d8a701312787a3eeef42034b8c8a9a0fbe9` |
| [WebSocket masking example](../examples/protocol/mask.go) | `MaskPayload` walks a whole frame payload with a four-byte key copied by value. A new call restarts its offset at zero. | `d6ab89030402a8743532e8c1ef3cfa536688efe3d9e29a4f935325102ebbda78` |
| `code.hybscloud.com/zws`, `mask.go` | [Word masking](../internal/refine/word_mask.lean.txt) on identical or disjoint spans. The destination covers the source. The caller supplies the number of earlier payload bytes in this frame. | `8a57e21ca64e8ce5c0e78424f744660210d37d2f81859e94509ffdb1e4bf89bc` |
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

For the word loop, run `koto refine -timeout 15m -o /tmp/word.lean websocket /path/to/zws/mask.go`. The [reader](../internal/refine/word_mask.go) checks the little-endian loads and stores, rotation, loop bounds and tail indexing. Lean checks the extracted phase against the four-byte key. Each eight-byte word leaves the phase unchanged. The `split_mask` theorem covers every split, including a change of span where the 64-bit offset wraps. A new frame starts at zero.

For a text receiver, the checker resolves the continuation opcode at the Go comparison. Lean checks that the comparison selects exactly wire opcode zero and uses that decision when admitting data for an open message. If the opcode is declared in another file, pass that file from the same package build after the receiver, as in `koto refine -o text.lean websocket-text receiver.go opcodes.go`. [RFC 6455 §5.2](https://www.rfc-editor.org/rfc/rfc6455.html#section-5.2)

Each rejection in the frame admission check must return the corresponding package error. For example, a local `var ErrBufferFull error` would make `return ErrBufferFull` report success when the frame exceeds assembly capacity. The reader rejects that binding. If the package declares its errors in an omitted file, the build must supply the documented sentinels.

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

In the text profile each byte range and outstanding count comes from the Go loop. Both quantity guards come from the reached header block. Each call to `parseHeader` must leave its byte charge on the caller’s connection. Otherwise two successive two-byte frames could both pass a three-byte limit.

Before frame admission, the reader rejects reassignment of the receiver `c` and taking its address `&c`. Borrowing a field with `&c.input` is valid. A `defer` in the method itself could change the charge on return, so only helpers may defer calls.

Header decoding and callbacks must preserve the open message between frame checks. The caller supplies valid decoded lengths, ordered unmasked data, correct positive limits and a live serialized receiver. A failed check ends the attempted message. Package state machines, packet I/O, scheduling and complete RFC conformance have separate obligations. [Text contract](../realization/network.md#continuing-an-open-text-message)

### Moving a partly read QUIC integer

Suppose two receivers hold different byte buffers. To compare their next integer read on **every** future suffix, compare the current value and consumed width, then repeat on copies with `01 02 03 04 05 06 07` appended. If both results agree in both comparisons, every future return agrees. Seven bytes are necessary in the worst case. The prefixes `c0` and `c1` both keep returning `(0, 0)` through six more bytes. A Lean client of the decoder certificate can run `equivalentPrefixes ConsumeVarint.extracted p q` and apply `equivalentPrefixes_exact ConsumeVarint.source_refines p q`. [Proof and executable check](../Proof/QUICPrefix.lean)

When both sides know the read is pending and the successor has no prior bytes, **55 bits** are necessary and sufficient for a fixed-width checkpoint. A seven-byte pending prefix has 54 free bits because its first two bits must announce an eight-byte integer. The empty prefix also needs a distinct code. `prefixCode` fits every pending prefix into 55 bits, and `restorePrefix` recovers the exact bytes. With byte-aligned storage the field takes seven octets. Framing, physical ownership and transfer costs belong to the host. [Checkpoint bounds and inverse](../Proof/QUICPrefix.lean)

An application can derive a smaller checkpoint from its legal inputs. Give both receivers the same table of distinct reachable pending prefixes. An index into the table restores the original bytes. Every two entries have a distinguishing future, so a table with `n` entries requires exactly `n` possible messages. For example, if the only legal first bytes of a two-byte field are `40` and `41`, a pending receiver holds one of `[]`, `[40]`, or `[41]`. Two fixed bits suffice, and one bit cannot distinguish all three. [Vocabulary theorem](../Proof/QUICPrefix.lean)

The next parser can see more. For example, `40 01 01` and `40 01 02` agree on the first integer for every suffix, but leave different bytes for the second read. If a successful read hands the unread suffix to an arbitrary continuation, the seven-byte experiment distinguishes **every different input buffer**. [Composition theorem](../Proof/QUICPrefix.lean)

A multiplayer ballot can use a smaller contract. Suppose the game reads just the low bit as the vote and passes every unread byte to the next parser. A replacement receiver needs exactly **three bits** at an arbitrary pending cut. Zero means the first byte has yet to arrive. The other seven states count the bytes still needed. Once the last byte arrives, its low bit gives the vote. For example, `80 00 40` and `c0 00 00 00 40 00 00` both need one more byte. Appending `01 0e` yields a yes vote and leaves `0e` for the next parser in both cases. On a short chunk, update the count with `advance`. The next worker can discard the chunk and use that count to continue. The proof covers every future suffix and shows that all eight states can be distinguished. [Ballot observation and proof](../Proof/QUICVote.lean)

### Reading the ballot with one byte of credit

Suppose the sender can deliver one stream byte and gets more credit only as the receiver consumes bytes. The first byte `c0` announces an eight-byte integer. A reader that waits for the full integer consumes zero bytes, so the other seven cannot arrive under this policy. The ballot reader can consume `c0` immediately and remember seven. Each subsequent nonempty read then advances the cursor. On the last byte the reader returns the vote and stops before the next field. QUIC lets the receiver choose when to advertise credit. [RFC 9000 §4.2](https://www.rfc-editor.org/rfc/rfc9000.html#section-4.2)

`VoteCursor.Step(first, second)` takes two consecutive borrowed spans from the stream owner. Call `Consume(step.Used)` on that owner. Once it succeeds, pass `step.Next` to the worker handling the next read. When `step.Ready` is true, `step.Yes` is the vote and the owner's cursor is at the next field. For example, after consuming `c0`, a read of `00 00 00 | 00 00 00 01 0e` consumes seven bytes across the two spans, returns yes and leaves `0e`. The host handles end-of-stream and reset. [Go example](../examples/protocol/vote.go) · [Fragment and span tests](../examples/protocol/vote_test.go)

The Go reader returns the same vote and unread bytes for every division into grants and every split within a grant. When each grant is credited once and the next worker receives the updated cursor, it evaluates **at most two payload indices per ballot**. The first octet selects the width and the last supplies the vote. A one-byte field uses the first load for both. On an eight-byte grant one load cannot always determine both the vote and the length left for the next parser. [Reader and load bounds](../Proof/QUICVote.lean)

### Retrying the last ballot read

Suppose a worker can exit on either side of `Consume`. The stream owner survives, serializes reads and knows the absolute offset it has acknowledged. After the first nonempty `Step`, call `step.EndAt(offset)` with that step's **starting** offset. Keep the receipt with the ballot before consuming any bytes. Each replacement calls `end.Cursor(ownerOffset)` to resume from the current position. The same receipt works across every short read. [Go example](../examples/protocol/vote_end.go) · [Tests at every cut](../examples/protocol/vote_end_test.go)

When a step returns `Ready`, record `step.Yes` under the ballot's identity before consuming its last bytes. On a retry, `end.Remaining(ownerOffset)` gives the distance to the field end. At zero, return the saved vote and leave the next field untouched. Saving the result matters even for a one-byte final read. The last byte could have been `00` or `01`, and after consumption both leave the same offset and unread stream. [Credit and result proofs](../examples/protocol/vote.lean)

Why store the end modulo nine? At offset eight, an eight-byte ballot ending at eight needs zero bytes and one ending at sixteen needs eight. Both ends are zero modulo eight. The possible remaining counts are zero through eight, so a receipt written once from the field end needs exactly nine distinct values when the owner's offset is its only side information. More generally, for an interval of `n` possible distances, every optimal encoding repeats with period `n` on eligible ends. [Receipt bound and characterization](../Proof/CursorReceipt.lean)

The owner can keep just its offset modulo nine. Start at the phase of the first byte and advance it after each successful consumption, including reads of other fields. Pass that phase to `EndAt` and `Cursor`. The `quic-vote` certificate checks the complete two-span Go step and all three receipt methods. It derives the receipt from the first nonempty grant, checks every reached index and integer conversion, and verifies the vote and unread suffix after recovery. The source reader accepts the documented control flow and extracts its byte operands. The supplied files form the closed Go package for this check. [Go reader](../examples/protocol/vote.go) · [Go receipt](../examples/protocol/vote_end.go)

For example, a worker can read the final `01` and exit before it publishes yes. Its successor sees the same end receipt whether the final byte is `00` or `01`. Each independently publishable attempt must inspect that byte until an answer is saved. With two lost answers and a successful third attempt, the final byte alone costs three loads. A retry after final credit uses the saved answer. [Exact retry bound](../Proof/QUICVote.lean)

```sh
koto refine -o /tmp/Ballot.lean quic-vote examples/protocol/vote_end.go examples/protocol/vote.go
```

Use `quic-vote-end` with the same two paths to check the receipt methods under externally supplied step counts.

### Recovering from a ring slot

A ring slot records the offset modulo the buffer capacity. Consider a ring with 128 slots. Offsets 0 and 128 occupy the same slot, but their phases modulo nine are 0 and 2. If the owner retains only the slot, a different end receipt with **ten** possible values suffices. With only eight slots, the same field end and slot can mean either zero or eight bytes remain. Even sending the full end cannot resolve those two cases. [Ballot lower bound](../examples/protocol/vote.lean)

For a ring of positive capacity `q` and a positive number `n` of consecutive distances, recovery requires `q ≥ n`. Put `a = ⌊q / n⌋`. Each receipt value can serve at most `a` ends per lap, so the smallest alphabet has `⌈q / a⌉` values. The sender computes `((a × end) mod q) div a`. The decoder uses the high end of that numbered group to recover the distance with fixed arithmetic. [Encoder, decoder and optimality proofs](../Proof/RingCursor.lean)

Keeping the original `n`-value receipt requires an owner observation that determines the cursor modulo `n`. Starting with a ring slot, the owner needs an additional `n / gcd(q, n)` possible values. A lap counter modulo that number suffices. For the 128-slot ballot ring, a nine-value receipt needs **nine** extra states at the owner. A ten-value receipt uses the slot alone. Both receipts fit in four bits. [Checked storage tradeoff](../examples/protocol/vote.lean)

This minimum also has a graph interpretation. Two end positions need different labels when one slot can observe them at different admissible distances. Their graph is a power of a cycle, whose chromatic number is known. The recovery theorem connects that number to a stream owner, a decoder and the ordering of byte consumption. [Witsenhausen on zero-error side information](https://ieeexplore.ieee.org/document/1055607/) · [Jiménez and Valencia-Pabon on coloring powers of cycles](https://www-lipn.univ-paris13.fr/~valencia/papers/colpow2.pdf)
