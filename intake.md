# Using Koto

Start with a promise a caller can observe. For example, an echo service sends back exactly the bit it received and releases its buffer before returning. The program can specify both actions. To decide when the release is safe, the host must also account for outstanding I/O.

Use the [architecture](architecture.md) to separate three questions.

1. What behavior and residual obligations does the component promise?
2. Which implementation and host can realize that contract, with what evidence?
3. If execution changes while running, how are its outstanding obligations preserved?

The [realization interface](realization/contract.md) spells out these obligations. Choose a language fragment that expresses the promise and state what you assume about the host. If the fragment cannot express part of the promise, identify the extension you need before claiming that guarantee.

## Give a coding agent one decision

Start with the participant that has enough information to make the decision. In the [two-room puzzle](examples/penalty-kick/gate.md), each player knows one symbol. Only the gate knows both. To change when the gate opens, give the agent the gate’s source, the meaning and order of its messages, and the expected result for each pair of symbols.

The agent can keep the generated clients out of its prompt. The tools still use their saved graphs to check the whole exchange.

1. **Check the edit.** Run `koto check -json gate.koto`. Inspect the [result type and remaining obligations](tooling.md#reading-a-check-report). A local error can usually be addressed in this file.
2. **Test the rule.** Export the changed graph and run `koto link` for each lineup. Compare both replies and all three return values with the expected result. If a row fails, give the agent that lineup, its expected result and the reported messages.
3. **Build the affected code.** Generate the gate with `koto compile`. Recheck the saved output with `koto check -target` and exercise it with the clients. For a [Go host](compiler.md#compilation-and-verification), use the same binding and package for both commands.

Expand the scope when an assumption changes. For example, a client that predicts whether the gate will open also implements the rule. Include its prediction in the tests. If a change affects who can release a buffer, follow the operation into the host.

## Follow a buffer through an exchange

The [echo endpoint](examples/branching/echo.koto) owns a buffer named `payload`. Its session `?Bool.!Bool.end` permits a close after one receive and one send. Both branches close the session, release the buffer and return the bit.

From the repository root, [check the source](tooling.md#machine-readable-results) and verify the saved instruction graph and proof against it.

```sh
echo_dir=examples/branching
koto check -timeout 30m -json "$echo_dir/echo.koto"
koto ir -check -o "$echo_dir/echo.kir" "$echo_dir/echo.koto"
```

The source report lists `close` and `release.payload` as separate host operations. To see why, replay the [recorded trace](examples/branching/trace.json) up to three different points. In the same shell, use `jq` to take the first eight, nine and ten events in turn.

```sh
out=$(mktemp -d)
for n in 8 9 10; do
  jq --argjson n "$n" '.events |= .[:$n]' "$echo_dir/trace.json" > "$out/$n.json"
  koto trace -events "$out/$n.json" "$echo_dir/echo.kir" > "$out/$n.report"
  jq -c '.execution | [.events, .residual.HasSession, .requests_drained, .source_done]' "$out/$n.report"
done
```

| Events | Session open | Requests drained | Source done | What just happened |
| --- | --- | --- | --- | --- |
| 8 | `false` | `false` | `false` | The session closed. Request 7 still borrows `payload`. |
| 9 | `false` | `true` | `false` | The final completion ended the loan. The endpoint still owns the buffer. |
| 10 | `false` | `true` | `true` | The host committed the release and the endpoint returned `false`. |

At event 9 the endpoint **can** release the buffer. At event 10 it **has** released it. Try changing only the ninth event so that the runtime expects another completion. The following trace should fail at event 10.

```sh
jq '.events[8].more = true' "$out/10.json" > "$out/live.json"
koto trace -events "$out/live.json" "$echo_dir/echo.kir"
```

Koto rejects `release "payload"` because request 7 is still live. The program is unchanged. The difference is the evidence the host supplied for the release. [Trace assumptions](realization/execution.md#acceptance-and-output) · [Go host and compiler](examples/branching/README.md)

## Identify the Model

| Subject | Koto representation |
|---------|---------------------|
| Values and computations | `τ` and `Eff[τ]`, `Cont[R,τ]`, or `Expr[τ]` |
| Protocol | Local session `S` and global choreography `G` where applicable |
| Operations | Effect row `Δ` and declared constraints `K` |
| Ownership | Linear authority `Θ` |
| Context | Modal/coeffect requirements and observations `χ` |
| Realization | Runner evidence `Μ` |
| Progress | Temporal and liveness obligations `Φ` |
| Results | `Obs[P,E] = P × Ctrl[E]` |
| Policy | Explicit endpoint-control policy `Π` |

Use the [notation ledger](notation.md) for each symbol's sort and expansion. An omitted plane must be unchanged, a declared unit, or explicitly supplied by the enclosing statement.

## Derive and Check

1. State the term, type, effects, ownership flow, session transformer, and required property.
2. Derive the judgment using the [typing rules](typing.md) and the relevant [specification companions](INDEX.md#specification).
3. Reduce under the declared premises; preserve the distinction between `ok`, `wouldBlock`, `errMore`, and `fail(e)`.
4. Map the model to the chosen target using an explicit correspondence witness.
5. Check the claim at its stated scope. Distinguish a specification, a checked model, a runtime test, and a proved implementation refinement.

The [compiler guide](compiler.md) and [runnable Go exchange](examples/compiler/README.md) show how to bind actions to concrete methods. The [workflow catalog](skills/INDEX.md) covers design, review, debugging and verification. The [runtime roles](rules/runtime/packages.md) describe target implementations and add no dependencies to the specification.

## Mechanization

Start with the [checked sequencing example](examples/checked-sequence.md), then read the [fragment correspondence](correspondence.md) and [Lean proof requirements](rules/workflow/proofs.md). The checker also accepts [finite received-value branching](realization/branching.md), with its own proof and realization boundary. The broader theorem sheets remain obligations unless supported by a matching named artifact.

## Documentation

Keep Koto's definitions, reusable examples, rationale, and proof correspondence in this repository. Models and implementation evidence for another product belong with that product. Explain public contracts directly and document only the assumptions required to use or validate them.
