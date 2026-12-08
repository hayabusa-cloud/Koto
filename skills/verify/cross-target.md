# Skill: Cross-Target Codec Verification

## Trigger

verify interop, check wire format, codec parity, cross-target, binary compatibility

Requires a finite schema `M=[(f_i:τ_i)]_{i∈I}`, its elaboration `τ_M=elab(M)`, and at least two target mappings or codecs. Missing implementations leave [parity obligations](../../rules/target/parity.md), not runtime results.

## Result

For each target with an executable codec, compare its layout, encoded bytes and cross-decoded values. Include the protocol state machine when one is present. Record unimplemented mappings as obligations.

## Workflow

### 1. Select Target Artifacts

For each required target, identify one of:

- generated codec source;
- handwritten codec claimed to correspond to the Koto schema; or
- target-mapping proof obligations when no generated source exists.

Classify which targets have executable artifacts and which targets remain
declarative obligations.

### 2. Verify `LayoutWitness_Ω` Consistency

For each message schema `M`:
1. Extract the canonical field order from `LayoutWitness_Ω(M)`.
2. For each selected target with executable or handwritten codec artifacts,
   extract the field order from that target's marshal/unmarshal surface.
3. Check every target order against `LayoutWitness_Ω(M)`.
4. All executable targets must preserve the same fields in the same order;
   declarative targets retain the corresponding obligation.

### 3. Construct Canonical Test Message

Pick representative values of `τ_M` from the schema and its explicit
`WireRep_Ω` clauses. Include boundary values for every declared integer width,
dynamic length, sum tag, and malformed-input limit. Do not introduce a target
type such as `Int32` or `String` unless a named adapter in `Ω` maps it to a Koto
source type.

### 4. Byte-Level Comparison

For the canonical message:
1. Encode in each selected executable or handwritten target artifact.
2. Capture each target's hex dump.
3. Compare every dump against the `LayoutWitness_Ω(M)` byte-order and field
   layout obligations.
4. All selected executable target dumps must be byte-identical.

For example, suppose `Ω` encodes `Int` as a signed 32-bit big-endian
integer and prefixes `payload:Bytes` with a 32-bit big-endian length.
The integer `0x12345678` followed by the four payload bytes `DE AD BE EF`
then gives these expected bytes on each illustrated target.

```text
Go:         12345678 00000004 DEADBEEF
C#:         12345678 00000004 DEADBEEF
TypeScript: 12345678 00000004 DEADBEEF
```

### 5. Cross-Decode

Have each executable target decode the bytes from every other executable
target. Check both directions for each pair.

```text
∀A,B ∈ selected_executable_targets.
  A ≠ B ⇒ Decode_B(Encode_A(msg)) = msg
```

If a target is used as a convenient reference during testing, record it as a
test harness choice only. No target implementation is the source authority;
`M`, `elab(M)`, and `LayoutWitness_Ω(M)` are the authority.

### 6. Protocol State Machine Verification

For each protocol:
1. Enumerate reachable source and target states.
2. Construct a bijection from source states to each target's states.
3. Verify the bijection preserves actions, branch labels, terminality, and
   transitions.
4. Verify dual endpoint transitions are complementary in all executable
   targets.

Do not require identical host enum ordinals or method signatures unless a
separate ABI or public-API profile explicitly requires them.

### 7. Document the interoperability cases

Where the target publishes codec documentation, identify the supported
message types and encoder/decoder pairs. Give a test vector with its expected
bytes, the value each decoder must return, and a command that runs the case.

## Constraints

- Must not claim runtime parity when only declarative target-mapping obligations
  are available.
- Must compare field order, byte order, and padding behavior before claiming
  byte-level parity.
- Keep verification results with the target model.
