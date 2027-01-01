# Nonblocking Session Runtime Bridge

This example follows one send from its session type to a host operation. For a running implementation of the queue behavior, see the [multiplayer vote](lobby/README.md#bounded-session-transport).

Suppose the queue is full. The sender keeps its byte string and the pending send. Once the queue accepts the payload, the session advances to `end`. The peer can read the payload later.

<a id="lift"></a>

## Type the send

Let `p` be the sending role and `q` its peer. The payload is unrestricted, so the session step transfers no `Θ` authority:

```text
Γ = frame:Bytes
Θ₀ = ·
Δ_send = {sess::Send[Bytes]}

Σ₀ = {p↦!Bytes.end, q↦?Bytes.end}
Σ₁ = {p↦end,        q↦?Bytes.end}

e_send = send[Bytes] frame

D_send : Γ | · ⊢ e_send @ p : Eff[Unit] | Δ_send ▷ · ; ψ_send:Σ₀⇒Σ₁
ξ_send = reify_{D_send}(e_send)
```

The contextual step is typed independently from its runner realization:

```text
Γ | · ⊢ ξ_send @ p : Expr[Unit] | Δ_send ▷ · ; ψ_send:Σ₀⇒Σ₁

Γ | · ⊢ stepObserve(true,ξ_send) @ p
  : Frontier[Bool,Unit;Δ_send] | Δ_send ▷ ·

μ ~ abs(·,Σ₀,ξ_send)
D_run : μ ; true ⊢_Μ stepObserve(true,ξ_send) ⇓ f ; μ'
D_route : routedFrontier(f,readOnly(·),Φ,Π)
ρ = routeEvidence(D_run,D_route) ∈ R_out
q_out(ρ) ∈ Ctrl[HostError]
```

<a id="reduce"></a>

## Observe a send attempt

Before the session handler accepts the action, observation exposes a pending state and preserves the session frontier:

```text
stepObserve(true,ξ_send)
  ↦ frontier(suspend(pending^ψ_send(
       sess::Send[Bytes], observe(true,frame), k)))

actionSessCap(pending^ψ_send(
  sess::Send[Bytes],observe(true,frame),k)) = ψ_send

suspSessCap(pending^ψ_send(
  sess::Send[Bytes],observe(true,frame),k))
  = ψ_send;sessCap(k)

sessionCtrl(p,send(frame)) = wouldBlock
  ⇒ Σ_after = Σ₀
  ∧ Θ_after = ·
  ∧ q_out(ρ) = wouldBlock
```

Only successful session realization enables the source session transition:

```text
sessionCtrl(p,send(frame)) = ok
  ⇒ J_K[perform^ψ_send sess::Send[Bytes](frame)]
       ↦K J_K[pure ()] with Σ₀ @ p := end
  ∧ Σ_after = Σ₁
  ∧ q_out(ρ) = ok
```

The queue-backed send is atomic in this realization profile:

```text
image(q_out_send) ⊆ {ok,wouldBlock} ∪ {fail(e) | e:HostError}
errMore ∉ image(q_out_send)
```

`q` reaches `end` only through its own checked receive step; the sender never advances the peer role implicitly.

<a id="verify"></a>

## Check the send contract

The selected session handler covers `sess::Send[Bytes] ∈ Δ_send`. The send carries an unrestricted payload, so `Θ₀ = Θ_after = ·`. The two endpoints agree on the payload and direction by `dual(!Bytes.end) = ?Bytes.end`.

| Result observed by the sender | Session after the attempt |
|---|---|
| `q_out(ρ) = wouldBlock` | `Σ_after = Σ₀`. The sender still owes the send. |
| `q_out(ρ) = ok` | `Σ_after = Σ₁`. The peer still owes its receive. |

These outcomes are distinct from each other and from `errMore`. This queue accepts a send atomically, so `errMore ∉ image(q_out_send)`. A host failure can still produce `fail(e)`.

The runner derivation `D_run` shows how the memory `Μ` materializes the frontier `f`. The routing derivation `D_route` supplies its temporal and policy evidence. Together they give `ρ = routeEvidence(D_run,D_route)`, whose control is obtained by `q_out : R_out → Ctrl[HostError]`. Caller ownership must come from the source resource judgment. Recovering a runner history from a control result requires separate route evidence.

At suspension, the continuation has no further session action (`sessCap(k) = id_Σ`). The pending send therefore accounts for the whole session transition. For the suspension `s` below, both transformers are known exactly.

```text
s = pending^ψ_send(sess::Send[Bytes],observe(true,frame),k)
actionSessCap(s) = ψ_send
suspSessCap(s)   = ψ_send
```

<a id="compile"></a>

## Compile the send to Go

The following mapping specifies what a Go implementation must preserve for the `Bytes` example. It reifies a `kont` computation and decodes the pair returned by `step.StartExpr`.

```text
⟦frame⟧ = frame
action(D_send)=(sess::Send[Bytes],frame)
sessionArgIR_Ω(sess::Send[Bytes],frame)=⟦frame⟧

⟦e_send⟧_C =
  SessionPerformIR_{D_send}(
    sess::Send[Bytes],sessionArgIR_Ω(sess::Send[Bytes],frame),ψ_send)

emit_Ω(⟦e_send⟧_C) =
  kont.Perform(sess.Send[[]byte]{Value: ⟦frame⟧})

⟦stepObserve(true,ξ_send)⟧_C =
  decodePair_Ω(
    step.StartExpr(true,
      kont.Reify(kont.Perform(sess.Send[[]byte]{Value: frame}))))
```

`decodePair_Ω` inspects the `step.View.Completed()` result. The completed branch keeps the final contextual state. The suspended branch ignores the zero value supplied as a placeholder.

The [lobby adapter](lobby/session.go) handles one `byte` at a time. It constructs the operation directly with `kont.ExprPerform`, then calls `takt.Step` and `sess.Advance`. This illustrates how to keep a send pending on a full queue. The mapping below specifies the additional evidence required for the byte string example.

The Go compilation is admissible exactly when the following conditions hold together. The IR must be the `SessionPerformIR` for `D_send` shown above. The [send checks](#verify) must establish handler coverage, linear ownership, duality, the session state after each outcome, the boundary between runner evidence and source ownership, and the distinction between control results. Any coercion, ownership change, scheduling decision, use of runner memory, or claim of completion must be explicit.

Finally, there must be a well-formed host manifest under which emission produces a checked Go target and erasing the send's session index is valid.

```text
∃𝓗_send:HostManifest_K, g_send:Target_K.
  WFHostManifest(𝓗_send)
  ∧ checkedEmission_Ω(⟦e_send⟧_C,𝓗_send,g_send)
  ∧ checkedSessionErase_{Ω,𝓗_send}(⟦e_send⟧_C,ψ_send)
```

## Local References

- [Koto formal system](../kernel.md)
- [Koto typing](../typing.md)
- [Koto reduction](../reduction.md)
- [Runner realization](../realization/runner.md)
- [Koto compilation](../realization/compilation.md)
