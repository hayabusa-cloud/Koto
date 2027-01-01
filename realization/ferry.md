# Compiling typed merges and table calls

[Realization](INDEX.md) · [Proof](../Proof/Ferry.lean)

An application supplies a word domain of size Nₛ for each sort s, a family of typed binary functions and a final observation at each sort. Values are natural numbers less than Nₛ. The fragment assumes fixed immutable domains and tables. It does not require a protocol-specific type or an application proof dependency.

    pₛ ::= input a | merge pₛ pₛ | apply e pᵢ pⱼ    e : i × j → s

Evaluation reads each leaf, merges by bitwise OR, and applies the supplied functions. `Fits` checks the ranges of all subexpression results. OR on two in-range operands is closed at power-of-two sizes. Other sizes may need a stronger source invariant.

## Layout and execution

For a call from i and j, reserve Nᵢ Nⱼ result words. The address of (a,b) is Nⱼ a + b. The compiler constructs the flat array by indexing the source function with the quotient and remainder. `cell` and `output` prove that checked indexing succeeds and returns the specified answer at every valid address.

Compile a leaf to a push, a merge to two subprograms followed by OR, and a call to two subprograms followed by a lookup. The instruction determines the table. The evaluation stack holds untagged words. `lower` quantifies over every stack tail and instruction continuation. Running the compiled prefix has exactly the effect of pushing the specified value and prepending the direct operation trace to the continuation's trace. The continuation may fail. `exact_run` discharges the final observation read and proves success for a whole well-formed expression.

| Construct | Additional direct operations | Observed operand |
|---|---|---|
| Input | One load | Word value |
| Merge | One OR | No table |
| Application | One lookup | Typed operation and flat address |
| Finish | One read | Sort and output index |

For example a unary repair can use an auxiliary second input whose only word is zero. Its stride is one. The direct trace for the standalone repair includes the received word, a load of zero, a read at the received word's index and the final observation. A specialized unary table can instead be used outside the expression machine. Its loading discipline must be justified separately.

## Cost boundary

`cost` equates emitted instruction count to direct trace length, excluding the separate finish step and accounting for any supplied continuation. The stronger ordered trace equality includes the values and addresses. This is zero extra work for **those operations** relative to the specified direct expression evaluator. It charges repeated subexpressions each time they occur.

The cost model abstracts stack management, validation branches, instruction dispatch, address arithmetic, table construction, packing, allocation, caches and external communication. A physical interpretation requires native word fit, addressable tables and safe arithmetic. Dense tables can grow exponentially with the width. The proof does not establish a Go compiler transformation, machine-code equality or a time bound.

`safe` pairs the expression theorem with the independent [loan semantics](../Proof/Lifetime.lean). Given an initially safe host execution following the loan rules, retiring storage borrowed by an initially live operation requires its terminal completion in that run. The expression trace does not generate those host events.

## Replay

The checked build used Lean 4.35.0 and its bundled libraries. The project pins the toolchain. A clean proof build needs only the Lean sources, Lake project files and toolchain file.

```sh
lake build Proof.Audit
out=$(mktemp -d)
lake env leanexport Proof.Ferry -- Koto.Ferry.cell Koto.Ferry.output Koto.Ferry.bound \
  Koto.Ferry.chain Koto.Ferry.lower Koto.Ferry.exact_run Koto.Ferry.cost Koto.Ferry.safe > "$out/ferry.export"
lake check --from-export "$out/ferry.export" --paranoid
```
