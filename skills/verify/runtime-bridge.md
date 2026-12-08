# Skill: Verify Runtime Bridge

## Trigger

verify runtime bridge, audit runtime mapping, iox, kont, sess, cove, takt,
bridge consistency

## Result

Trace a source operation through its checked IR to the emitted code and the runtime package that handles it. Identify the exact source derivation and any host behavior still assumed.

## Workflow

### 1. Identify the owning package

Use the [runtime package guide](../../rules/runtime/packages.md) to find
which part of the operation each package implements.

| Koto Surface | Owning package |
|--------------|----------------|
| `Obs[P,E]`, `Ctrl[E]`, `Outcome[τ_e]`, `match_o`, and backoff after a blocked I/O result | `iox` supplies the control classifications and backoff. |
| `Eff`, `Cont`, `Expr`, `handle`, `reify`, `reflect` | `kont` |
| Named `iox` policies and their staged `PolicyDelimiter_K` | `iox` classifies the result. `kont` realizes the staged delimiter. |
| `!τ.S`, `?τ.S`, `⊕`, `&`, `end` | `sess` supplies the operation and transport. Koto or the caller checks local session transitions, duality, and projection. |
| `Req`, `ReqExpr`, `View`, `Cmd`, `SuspensionView` | `cove` |
| A requirement that depends on earlier events | `tempo` supplies the observation of the event history. `cove` can test a requirement against it. |
| `Μ`, `stepObserve`, frontier materialization, runner lifecycle | `takt` |

### 2. Check the formal layer

Start with the term and its role in the [kernel judgment](../../kernel.md).
Find the [typing rule](../../typing.md) that permits the operation and the
[reduction rule](../../reduction.md) that specifies its result.

### 3. Check the target layer

Read the generated or handwritten target code. Identify which package it
actually calls and which parts of the contract it still assumes.

For a session action, follow `perform^ψ`, `ExprEffect^ψ`, or `BindFrame^ψ`
through `SessionPerformIR_D`, `SessionExprEffectIR_D`, or
`SessionBindFrameIR_D`, respectively. Before Go emission erases `ψ`,
`checkedSessionErase_{Ω,𝓗}` must use the same derivation `D`, match the
compiled payload or frame, and account for the corresponding session
transitions. For example, `sessionArgIR_Ω` preserves the payload of a
`Send[Unit]`. A `Recv[Unit]` takes no payload argument. [Target rules](../../notation/target.md#10--target-mapping-notation)

### 4. Check package-boundary consistency

`op(s)` identifies the operation in the source effect row `Δ_m`.
The dispatcher needs `request(s)`, which also carries the argument.
For `takt.Exec`, use `ExecRealization_Ω(D_m,d)`. The derivation `D_m`
keeps the source effects visible.

A blocked dispatch must keep the request and continuation available for
retry. On `errMore`, the adapter must resume once with the returned value,
show that the pending action has identity session transition
(`actionSessCap(s)=id_Σ`), and produce runner evidence that the route
is still live. For an action that changes the session, the dispatcher
must rule out this result. [Dispatcher contract](../../notation/target.md#10--target-mapping-notation)

### 5. Repair or Persist Reusable Drift

If the target differs from the model, identify the operation and the
observable difference. Record reusable corrections in the relevant target
or Koto documentation and update the links used to reach it.

## Constraints

Assign each operation to the package that implements it. When several
packages participate, identify what each supplies. Cite the target code
for an implemented binding and state any remaining correspondence obligation.
