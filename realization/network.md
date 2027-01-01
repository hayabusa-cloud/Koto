# Network Protocol Contracts

Koto checks the exchanges an application relies on. A host chooses how to carry them. The same endpoint can use a framed byte stream, a message service or a local queue when the binding preserves the required observations and resource lifetimes. For a live change the binding also has to account for partial messages, outstanding sends and borrowed storage at the switch.

The required guarantees can differ even within one game. A session may depend on the order of every vote. A [scoreboard update](ports.md#derive-a-handoff-table) may arrive twice or out of order. Koto derives which permissions the worker needs for a complete prediction. When a connection changes, [one batch](ports.md#changing-transport-with-updates-in-flight) can cover the outstanding permissions.

## Identify a delivery

In the [player and court example](../examples/ports/pair.json), the player acquires a buffer before sending its turn. The court starts by receiving that turn. The send has local position 1 and the receive has local position 0. Both belong to exchange 0 in the [linked schedule](ports.md#bind-a-custom-transport).

A host can match the delivery by its exchange number within that plan and session. It must also identify the peer from the route. For a late completion of a local operation, keep the position recorded when the host issued the request. Reading the current position when the reply arrives could assign an old reply to a new request.

## Protocol coverage

HTTP/2, WebSocket, and QUIC models refine existing Koto planes. Koto can check Go implementations of HTTP/2 window arithmetic, WebSocket masking, text decoding and message credit, QUIC integer width selection and decoding, and borrowed length-prefixed QUIC payloads. Admitting a complete protocol binding also requires evidence for the operations below. [Checked operations and source identities](../refs/protocols.md#supported-go-operations)

| Model | Obligations of a complete binding |
|-------|-----------------------------------|
| HTTP/2 | Connection and stream state, framing and HPACK, negotiated settings, DATA credit, reset and close, and borrowed storage |
| WebSocket | Message assembly, fragments, masking, control and close frames, negotiated extensions, and tunnel lifetime |
| QUIC (`zqic`) | Packet identities, stream offsets and final size, loss and retries, credit, cryptographic premises, paths, and datagram lifetime |

Each model declares its exact standard/extensions, supported fragment, peer assumptions, wire representation, host binding, errors, admission limits, and observation/resource maps. Use `Δ` for operations, `Θ` for owned resources, `Σ` for protocol state, `Μ` for realization evidence, and `Φ` for temporal obligations. Payloads and control remain in `Obs`; no protocol adds a control constructor or a kernel plane.

HTTP/2 DATA has stream and connection flow control; control-frame resources need separate bounds. WebSocket messages, fragments, and transport reads have different boundaries; control frames may interrupt fragmented messages. QUIC streams deliver ordered bytes without preserving STREAM-frame boundaries. Optional QUIC datagrams require a separate admitted contract. See the [standards record](../refs/protocols.md).

## Continuing an open text message

At a frame boundary a successor may need to decide whether an incoming suffix can finish the current text message. Its remaining capacity is the smaller of the message limit and the active assembly capacity, less the bytes already charged. Streaming uses the message limit. A character may span multiple fragments. Admitted Ping and Pong frames preserve the text state. The checker takes an established, extension-free message, decoded frame lengths, ordered payload bytes of those lengths, serialized access and callbacks that allow delivery. [Frame correspondence](../Proof/WebSocketReceiver.lean)

Two histories admit exactly the same completing suffixes when their UTF-8 state and remaining capacity agree, or when neither can finish even its current character. At a four-byte initial limit this gives 18 distinguishable answers across all reachable cuts. At a limit of `B ≥ 3` the exact count is `8B − 14`. A hypothetical increase of up to three bytes can distinguish all eight UTF-8 states even at zero remaining capacity. The Go connection fixes its limits at construction. [Reachability, counts and capacity changes](../Proof/WebSocketResidual.lean)

If a successor must publish the complete message, any viable history also requires access to the original payload prefix. Even an empty final fragment distinguishes two different ASCII prefixes. For a boolean completion decision, prefixes of the same length consisting entirely of ASCII share one state. The scan visits exactly the same octets as the recognized Go loop, including the first rejecting octet. This cost counts byte inspections. Buffer copies, header parsing, callback effects and physical migration have separate costs. [Completion and publication](../Proof/WebSocketResidual.lean) · [Scan cost](../Proof/WebSocketText.lean)

## Changing transports

Substitution must preserve the application's ordering, reliability, uncertainty, observation, and time requirements under the selected assumptions. Acknowledgment at a transport layer does not establish application commitment. Reset, close, or cancellation does not undo already performed effects.

## Host and Lifetime Evidence

An admitted binding names the concrete `urex` surface or another declared host, its source/API revision, submission acceptance, completion identity, buffer loans, queue credits, and retirement events. A local protocol state transition does not prove that a kernel request or borrowed buffer has retired.

Conformance cases must cover malformed/partial input, legal state transitions, flow limits, partial progress, retries, and shutdown. Tests support the named implementation-correspondence argument; they do not replace it. Physical timing and zero-overhead claims require the evidence stated in the [realization contract](../architecture.md#evidence-and-cost).
