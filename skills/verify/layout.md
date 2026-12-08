# Skill: Verify `LayoutWitness_Ω`

## Trigger

verify layout witness, layout witness, field order, codec layout

Applies to a finite schema `M=[(f_i:τ_i)]_{i∈I}` or codec requiring `LayoutWitness_Ω(M)`.

## Result

Compare the codec with one layout witness. Check field order, fixed offsets, dynamic boundaries and byte order, then verify the validation and normalization rules on that same witness.

## Workflow

### 1. Read the Witness

For each message schema, inspect `M`, `τ_M=elab(M)`, and the declared
`LayoutWitness_Ω(M)`. If an implementation exposes internal schema objects,
also inspect those objects and their normalized form.

Confirm the witness covers every declared field in declaration order.

### 2. Recompute the Expected Layout

Read the target profile `Ω` and require one `WireRep_Ω(τ)` for every field.
Koto supplies only these representation-independent facts:

| Source type | Required witness |
|-------------|------------------|
| `Unit` | `Fixed(0)` |
| `Bool` | `Fixed(1)` |
| `Int` | an explicit signed width and byte order |
| `Bytes` | an explicit length representation and bounds |
| every other source type | a named fixed or dynamic `WireRep_Ω` clause |

`String`, `Int32`, `FD`, host tokens, and CQE records are not implicit Koto
wire types. They require a named adapter or representation clause.

Verify that fixed offsets increase by the declared fixed size, and that each
dynamic representation declares how the following field boundary is recovered.
`TotalSize` may be finite only when every field representation is fixed.

### 3. Check the Validation Contract

Match the witness against the declarative layout validation contract:

1. fixed fields must not overlap;
2. dynamic boundaries must follow the declared length/delimiter rule;
3. if `TotalSize >= 0`, it must equal the sum of all fixed representations; and
4. an implementation diagnostic, when present, must map explicitly to the
   violated witness obligation.

### 4. Check Normalization Preservation

Confirm normalization preserves the witness without reordering or rewriting
field metadata. If a concrete implementation has normalized declarations,
inspect them as implementation evidence.

### 5. Check Backend or Target Consumption

Inspect all relevant generated or handwritten target codecs and verify they:

1. serialize fields in witness order;
2. preserve the byte order declared by each `WireRep_Ω` clause;
3. do not inject padding or backend-local reordering; and
4. use the normalized witness rather than reconstructing layout ad hoc.

### 6. Durable Output

Record reusable verification results with the target model and link any relevant cross-target codec checks.

## Constraints

- Must verify schema field order before target codec consumption.
- Must require BigEndian explicitly for every multi-byte `WireRep_Ω` in the
  canonical Koto wire profile; host byte order is never inherited.
- Must not reconstruct layout ad hoc when a normalized witness is available.
