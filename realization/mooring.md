# Admission masks and untagged data

[Realization](INDEX.md) · [Lean definitions and proofs](../Proof/Mooring.lean) · [Permission masks](../Proof/Wake.lean)

A source gives a nonempty complete finite list of rows, a permission predicate per writer, an input width w, and a function reading a row at a word. The semantic history records accepted writers and their aggregate word. It observes each admission result, deposit and final answer.

    event  ::= request v | put a | close
    output ::= gate Bool | stored | answer x

A request appends v if at least one row remains permitted by the entire history. Denial preserves the history and word. A deposit takes the bitwise OR with a. A close reads the last permitted row in enumeration order at the current word and resets. Duplicate rows are permitted. Whether a close is meaningful with no deposits belongs to the application.

## Lowering

Give each row one bit. Compile the initial mask, the per-writer masks, and an array of row arrays of length 2ʷ each. Represent a history by its surviving mask and word. The invariant requires a surviving row and an in-range word. The highest set bit selects a permitted row. Both indices of a close are proved valid.

| Event | Direct trace | Cost |
|---|---|---|
| Request, including denial | Load writer mask, intersect, test for zero | 3 |
| Deposit | OR into the current word | 1 |
| Close | Select bit, index row, index word, reset | 4 |

`Source.lower` shows exact step correspondence. `Source.execution` gives the entire ordered trace for every valid finite sequence from every valid initial history. `resume` composes two executions, including failure of partial table operations. `Source.cost` gives 3r + d + 4c for r requests, d deposits and c closes.

This is zero additional work **in the stated operation model** against direct code using the same masks, bit selection, layout and reset. It assumes constant-cost mask access and operations. The model does not price a multiword implementation, table construction, storage, bounds checks, dispatch, I/O or allocation. In the finite specialization a stage can materialize masks at concrete indices. No claim about CPU cycles follows.

## Host boundary

The permission history certifies decoder availability. The host must ensure that deposits come from admitted writers and that the close meets the application's completion rule. A local write completion and a remote installation receipt discharge different obligations. `Source.safe` combines execution with the existing loan theorem under an independent valid host run. It does not derive that run or connect every machine step to a physical event.

The application supplies the meaning of each row and the proof that selecting it preserves observations. The proof project imports only Koto modules. Check it with `lake build Proof.Audit` from the project root.

## Independent replay

Use the pinned toolchain and the proof checkers installed for the project.

```sh
out=$(mktemp -d)
lake build Proof.Audit
lake env leanexport Proof.Mooring -- Koto.Mooring.resume \
  Koto.Mooring.Source.initial Koto.Mooring.Source.grant Koto.Mooring.Source.chosen \
  Koto.Mooring.Source.preserved Koto.Mooring.Source.denied Koto.Mooring.Source.lower \
  Koto.Mooring.Source.execution Koto.Mooring.Source.cost Koto.Mooring.Source.safe \
  > "$out/mooring.export"
lake check --from-export "$out/mooring.export" --paranoid
```
