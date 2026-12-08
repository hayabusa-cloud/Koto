# Skill: Verify Session Linearity

## Trigger

verify linearity, session leak, resource not consumed, use after close

## Result

Follow each owned value on every branch through use, return, or an explicitly justified release. For a suspension, check both the pending action and the saved stack, including how their resource and session obligations survive erasure.

## Workflow

### 1. Identify Session Resources

Look up each active role `r_i` in the session frontier.

```text
Σ @ r_i = S_i
```

`Σ` records the protocol state. Track any owned endpoint handle or
capability separately in `Θ`. Check both when following a session action.

### 2. Trace Usage

For each role `r`, read the next action at the head of its session type
after guarded unfolding. The table shows what happens when the action
succeeds. On `wouldBlock`, the role still owes the same action.

| Action at `r` | Required session head | After `ok` |
|--------|----------|----------|
| `send[τ] v` | `!τ.S` | The sender advances to `S`. |
| `recv[τ]` | `?τ.S` | The receiver obtains a value of type `τ` and advances to `S`. |
| `select_l` or `select_r` | `S₁ ⊕ S₂` | The role advances to the branch it selected. |
| `offer {l→e₁; r→e₂}` | `S₁ & S₂` | The role enters the branch chosen by its peer. Both branch bodies must admit a common final frontier under `branchJoinΣ`. |
| `close` | `end` | Remove `r` from `Σ`. |

At `end`, `Σ` still contains an entry for `r`. A successful close removes it.
`closed_frontier(end)` records evidence of closure. The source rule
`T-CLOSE` leaves `Θ` unchanged. Any release of an owned host handle needs
its own declared resource transition. In the descriptor example,
`socket` remains available until the separate `release socket`.
[Session typing](../../typing.md#ii5--sessions) · [Checked example](../../examples/checked-sequence.md)

### 3. Check Exactly-Once Usage

Consume each endpoint authority once or return its exact residual endpoint. Neither dropping nor duplicating it is admissible.

### 4. Check Terminal Disposition

Account for each session endpoint in exactly one of these ways on each path.

- Follow the protocol to `end` and close it.
- Return it to the caller at its exact residual session type.
- Use a declared abort or finalization operation. Its
  `SessionAbortWitness(d;Σ,Θ,Φ,Π;Θ')` names the session disposition,
  the runner's finalization route, and the `declaredAuthorityFlow` transition.

Endpoint `fail(e)` alone is not a disposition and cannot release the session
implicitly.

### 5. Check Branching Consistency

An offer checks both branch bodies. Their outputs must agree on the state
of each role, including whether it has closed. A branch that closes the
endpoint and a branch that returns it open fail this check. Account for
any terminal exit under its declared disposition. A selection follows
the single branch the role chose.

### 6. Check Affine Resources

An affine value such as a one-shot callback can be used at most once.
Follow it to its use, its return at the exact residual type, or a rule
that discharges it. A second use duplicates the claim. Dropping the
binding from the resource row requires a justification.

- A `release` consumes the authority named by its rule.
- A handler may leave `k` unused under `handlerExit` when `cap(k)=·⇒·`
  and `sessCap(k)=id_Σ`. If the saved code still owes work on either
  front, resume it once or use a named terminal `sessionAbort` witness.
- To discard a suspension under `discardAdmissible(s)`, check three
  identities separately. They concern the whole resource transition
  `suspCap`, the pending session action, and the stored continuation's
  `sessCap`. An exceptional `discard_d(s)` needs a `SessionAbortWitness`
  and a matching target witness `abortWitness_{Ω,𝓗}(d,x)` in the selected
  manifest.
- Resuming on `errMore` requires `actionSessCap(s)=id_Σ` and evidence
  that the route is still live. A dispatcher for an action with a
  nonidentity transition must exclude that result. [Dispatcher contract](../../notation/target.md#10--target-mapping-notation)

For `View`, `IndexedView`, `Checked`, `CheckedExpr`, `Guarded`, and
`GuardedExpr`, check `ambientForm_{Ξ,Γ}(τ_c)` for an unrestricted
ambient type (`un(τ_c)`). The carrier has the usage `use(τ_a)` of its
focus. An affine or linear focus keeps the carrier in `Θ`. A `check`
that retains the carrier needs a read-only `borrowχ`. A consuming
`intoView` returns the focus once, in the original carrier on rejection
or in `View[τ_c,τ_a]` on success.

### 7. Check Stored Stack Ledgers

**Reading a stack.** Start from the staged typing derivation `D` at the
fresh formal answer. Apply each frame in stack order. At a delimiter,
interpret the actual body and check each operation clause at its own
capture. Project the session transformer after applying the whole stack.
The resource transitions compose at matching rows.

```text
stackCap(σ₁++σ₂)=stackCap(σ₁);stackCap(σ₂)
plugDeriv(D,σ₁++σ₂)=plugDeriv(plugDeriv(D,σ₁),σ₂)
```

**Capturing a continuation.** Both `splitHandler` and `splitPolicy`
identify a captured prefix `σ_i`, its delimiter, and the outer tail.
Putting those three parts back together must recover both transitions of
the original stack. A policy delimiter has
`sessCap(pd)=id_{out(transformer(D))}`. A stopping arm may drop the prefix
only when `stackCap(σ_i)=id_Θ` and `stackSessCap(σ_i)=id_Σ`. A retrying
arm consumes the continuation for `σ_i++[pd]` once. Check the reinstalled
policy on the open prefix, including any later policy requests.
[Stack and delimiter laws](../../metatheory/properties.md#saved-stacks)

**Suspending an operation.** First apply the resource transition
`opStep(op,v,Θ₀,Θ₁)` of the pending action, then the transition
`stackCap(σ):Θ₁⇒Θ₂` of the saved code. Together they give
`suspCap(s)=Θ₀⇒Θ₂` by `P-PRES-RESOURCE-SUSP`. The `pending^ψ` view
retains that whole transition. [Suspension laws](../../metatheory/properties.md#suspended-operations)

**Erasing a session index.** Follow `perform^ψ`, `ExprEffect^ψ`, or
`BindFrame^ψ` to its corresponding `Session*IR_D`. Under
`checkedSessionErase_{Ω,𝓗}`, the very derivation `D` must be targetable
under the selected manifest. For an operation, check its compiled payload,
`actionSessCap(s)=ψ`, and `suspSessCap(s)=ψ;stackSessCap(σ)`. For a bind
frame, check the compiled frame and its recorded transition. A `Send[Unit]`
still sends a payload. For `Recv`, `Close`, `SelectL`, `SelectR`, and
`Offer`, `sessionArgIR_Ω` supplies the unit token for an operation with
no argument. [Erasure conditions](../../notation/target.md#10--target-mapping-notation)

## Constraints

Check each possible selection and offer. An endpoint authority is linear.
A one-shot continuation is affine and needs a justified exit if unused.
When either is the focus of a contextual value, apply `P-COEFFECT-FOCUS`
and follow it to its residual type or named finalization.
