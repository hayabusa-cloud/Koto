# Cross-Target Parity Rules

Binary interoperability requires all participating codecs to implement the same wire layout.

## Scope

Let `M = [(f_i:τ_i)]_{i∈I}` be the message schema and `τ_M = elab(M)` its
source type. `T_exec` contains at least two of Go, C#, C++, TypeScript, and
WASM. Each member must have an executable codec for this schema and wire
profile `Ω`. For a target with only a mapping, the mapping's obligations can
be checked separately.

`byte_level_parity(M,T_exec,Ω)` holds exactly when the codecs follow the
shared layout witness below and satisfy the byte-equality and cross-decoding
equations for every value of `τ_M`. Every field needs a declared wire
representation. Codecs must emit the fields in the declared order and may
insert padding only where the wire profile specifies it.

## Layout Witness

The layout witness `LayoutWitness_Ω(M)` specifies the field order, each
field type's `WireRep_Ω(τ)`, and the byte order of multibyte fields. It
gives fixed offsets or a rule for finding the next field, the encodings of
any lengths and sum tags, and any fixed total size used for allocation.
Every codec uses that same witness, whatever its host's alignment, enum
representation, native integer width, or method signatures.

## Source-Type Representations

The source grammar does not assign an implicit portable width or host encoding:

```text
WireRep_Ω(Unit) = Fixed(0)
WireRep_Ω(Bool) = Fixed(1)

WireRep_Ω(Int) = SignedBigEndian(w)
  only when Ω declares w ∈ {8,16,32,64}

WireRep_Ω(Bytes) = LengthPrefixedBigEndian(w_len)
  only when Ω declares w_len and its bounds
```

`String` is not a Koto source type. A target string participates only through
a named adapter to a declared source representation, including its character
encoding, normalization rule, and length encoding. `Addr`, `Duration`,
`Outcome[τ]`, resource handles, sums, recursive values, and named composites
likewise require explicit `WireRep_Ω` clauses; no host representation is
inherited automatically.

For a fixed representation:

```text
fixedOffset(f_{i+1}) = fixedOffset(f_i) + fixedSize(WireRep_Ω(type(f_i)))
```

For a dynamic representation, the witness declares how the next field boundary
is recovered. Backends may optimize allocation from the witness but may not
change its bytes.

## Codec Correspondence

`codecCorresponds(t,M,Ω)` holds exactly when the executable codec follows
the field order in `LayoutWitness_Ω(M)`, uses the declared `WireRep_Ω(τ)`
for each field, rejects malformed input as `Ω` specifies, and round-trips
every source value.

```text
∀m:τ_M. Decode_t(Encode_t(m)) = m
```

Across any two distinct executable targets, the same value must encode to
the same bytes, and either target must be able to read the other's encoding.

```text
∀m:τ_M. ∀A,B∈T_exec. A≠B ⇒
  bytes(Encode_A(m)) = bytes(Encode_B(m))
  ∧ Decode_B(Encode_A(m)) = m
```

Representative values must be selected from `τ_M` and the wire profile. A test
vector never invents `Int32`, `String`, a length prefix, or an enum ordinal that
`M`, `elab(M)`, and `Ω` did not name.

## Protocol-State Correspondence

`protocolParity(G,T_exec,Ω)` requires an executable implementation of
protocol `G` at each target. At each target there must be a bijection
`β_t` between the source and target states that maps their initial states
to one another and preserves actions, branch labels, and terminal states.
Every source transition must have a matching target transition, and
conversely. Dual endpoints must offer complementary actions.

```text
β_t(initial_K) = initial_t
∀s,a,s'. transition_K(s,a) = s'
          ⇔ transition_t(β_t(s),encodeAction_Ω(a)) = β_t(s')
```

Identical host enum ordinals, type names, and method signatures are required
only when a separate ABI or public-API profile explicitly declares them.

## Verification Boundary

A runtime parity claim is justified exactly when `byte_level_parity(M,T_exec,Ω)`
holds and its evidence includes test vectors, byte dumps, round trips and
cross-decoding results. For a target
with only a declarative mapping, record the obligations its codec still
has to meet.

Use this rule when adding a codec or reviewing binary interoperability.
Claims about session fidelity or semantic equivalence need their own
evidence for `Σ`, `Obs`, `Φ`, and target correspondence.
[Cross-target verification](../../skills/verify/cross-target.md)
