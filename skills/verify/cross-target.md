# Skill: Cross-Target Codec Verification

## Trigger

verify interop, check wire format, codec parity, cross-target, binary compatibility

Start with a finite schema `M=[(f_i:τ_i)]_{i∈I}`, its elaboration `τ_M=elab(M)` and at least two target mappings or codecs. For a target without an implementation, record the [parity obligations](../../rules/target/parity.md) that remain open.

## Result

For each target with an executable codec, compare its layout, encoded bytes and cross-decoded values. Include the protocol state machine when one is present. Record unimplemented mappings as obligations.

## Workflow

### 1. Select Target Artifacts

List the generated or handwritten codec for each target and the schema it implements. If a target has only a mapping, record the proof obligations for that mapping. Identify which targets can take part in the executable checks below.

### 2. Verify `LayoutWitness_Ω` Consistency

Check each message schema `M` against its layout witness.

1. Read the canonical field order from `LayoutWitness_Ω(M)`.
2. Read the order in which each codec writes and reads the fields.
3. Compare both orders with the witness. Every executable target must preserve the same fields in the same order.
4. Record the same obligation for targets that have only a mapping.

### 3. Construct Canonical Test Message

Pick representative values of `τ_M` from the schema and its explicit `WireRep_Ω` clauses. Include boundary values for every declared integer width, dynamic length, sum tag, and malformed-input limit. Do not introduce a target type such as `Int32` or `String` unless a named adapter in `Ω` maps it to a Koto source type.

### 4. Byte-Level Comparison

Encode the canonical message with every executable codec, including handwritten implementations. Capture each byte sequence in hex and compare it with the byte order and field layout required by `LayoutWitness_Ω(M)`. All the encodings must be byte-identical.

For example, suppose `Ω` encodes `Int` as a signed 32-bit big-endian integer and prefixes `payload:Bytes` with a 32-bit big-endian length. The integer `0x12345678` followed by the four payload bytes `DE AD BE EF` then gives these expected bytes on each illustrated target.

```text
Go:         12345678 00000004 DEADBEEF
C#:         12345678 00000004 DEADBEEF
TypeScript: 12345678 00000004 DEADBEEF
```

### 5. Cross-Decode

Have each executable target decode the bytes from every other executable target. Check both directions for each pair.

```text
∀A,B ∈ selected_executable_targets.
  A ≠ B ⇒ Decode_B(Encode_A(msg)) = msg
```

If you use one target as a reference implementation, document that choice in the test harness. The schema `M`, its elaboration `elab(M)` and `LayoutWitness_Ω(M)` determine the expected behavior.

### 6. Protocol State Machine Verification

For each protocol, check how the codecs interact with its states.

1. Enumerate reachable source and target states.
2. Construct a bijection from source states to each target's states.
3. Verify the bijection preserves actions, branch labels, terminality, and transitions.
4. Verify dual endpoint transitions are complementary in all executable targets.

Do not require identical host enum ordinals or method signatures unless a separate ABI or public-API profile explicitly requires them.

### 7. Document the interoperability cases

Where the target publishes codec documentation, identify the supported message types and encoder/decoder pairs. Give a test vector with its expected bytes, the value each decoder must return, and a command that runs the case.

## Constraints

- Limit runtime parity claims to executable targets.
- Compare field order, byte order and padding before claiming byte-level parity.
- Keep verification results with the target model.
