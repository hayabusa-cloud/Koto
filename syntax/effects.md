# Koto Effect Signatures

These signatures are part of the [source grammar](../syntax.md).

## Reading an operation signature

A resource operation must specify its ownership flow for every admitted
input. The resource row `Θ` records all ownership. If an endpoint transfers a
resource to its peer, its session must declare that delegation explicitly.

## I.14  Effect Signatures

```text
Σ_iox   = { WouldBlock[τ_a]:τ_a⇝Unit, More[τ_a]:τ_a⇝Unit }

Σ_fd    = { Open:(Bytes×Int)⇝R[Fd], Close:R[Fd]⇝Unit,
            Dup:R[Fd]⇝(R[Fd]×R[Fd]),
            SetNonblock:(R[Fd]×Bool)⇝R[Fd],
            SetCloexec:(R[Fd]×Bool)⇝R[Fd] }

Σ_io    = { Read:(R[Fd]×R[BufReg])⇝(Int×R[Fd]×R[BufReg]),
            Write:(R[Fd]×R[BufReg])⇝(Int×R[Fd]×R[BufReg]),
            Readv:(R[Fd]×R[IoVecReg])⇝(Int×R[Fd]×R[IoVecReg]),
            Writev:(R[Fd]×R[IoVecReg])⇝(Int×R[Fd]×R[IoVecReg]),
            Preadv:(R[Fd]×R[IoVecReg]×Int)⇝(Int×R[Fd]×R[IoVecReg]),
            Pwritev:(R[Fd]×R[IoVecReg]×Int)⇝(Int×R[Fd]×R[IoVecReg]) }

Σ_sock  = { Socket:(Int×Int×Int)⇝R[Sock], Close:R[Sock]⇝Unit,
            Bind:(R[Sock]×Addr)⇝R[Sock],
            Listen:(R[Sock]×Int)⇝R[Sock],
            Accept:R[Sock]⇝(R[Sock]×Addr×R[Sock]),
            Accept4:(R[Sock]×Int)⇝(R[Sock]×Addr×R[Sock]),
            Connect:(R[Sock]×Addr)⇝R[Sock],
            Shutdown:(R[Sock]×Int)⇝R[Sock],
            Send:(R[Sock]×R[BufReg])⇝(Int×R[Sock]×R[BufReg]),
            Recv:(R[Sock]×R[BufReg])⇝(Int×R[Sock]×R[BufReg]),
            Sendmsg:(R[Sock]×R[BufReg]×Addr)⇝(Int×R[Sock]×R[BufReg]),
            Recvmsg:(R[Sock]×R[BufReg])⇝(Int×Addr×R[Sock]×R[BufReg]) }

Σ_ring  = { RingSubmit:(R[Ring]×R[SQE[Ring]])⇝(R[Ring]×R[Token[Ring]]),
            RingComplete:(R[Ring]×R[CQEBuf]×R[Token[Ring]])
              ⇝(R[Ring]×R[CQEBuf]×Shadow[Ring]×(Unit+R[Token[Ring]])),
            RingCancel:(R[Ring]×R[SQE[Ring]]×R[Token[Ring]])
              ⇝(R[Ring]×R[Token[Ring]]×R[Token[Ring]]),
            RingTimeout:(R[Ring]×R[SQE[Ring]]×Duration)
              ⇝(R[Ring]×R[Token[Ring]]),
            RingPollAdd:(R[Ring]×R[SQE[Ring]]×R[Fd]×Int)
              ⇝(R[Ring]×R[Token[Ring]]×R[Fd]),
            RingPollRemove:(R[Ring]×R[SQE[Ring]]×R[Token[Ring]])
              ⇝(R[Ring]×R[Token[Ring]]×R[Token[Ring]]) }

Σ_buf   = { BufAlloc:Int⇝R[BufReg], BufFree:R[BufReg]⇝Unit,
            PoolGet:Unit⇝R[BufReg], PoolPut:R[BufReg]⇝Unit }

Σ_timer = { TimerArm:(R[TimerFd]×Duration×Duration)⇝R[TimerFd],
            TimerDisarm:R[TimerFd]⇝R[TimerFd],
            TimerWait:R[TimerFd]⇝(Int×R[TimerFd]) }

Σ_event = { EventSignal:(R[EventFd]×Int)⇝R[EventFd],
            EventWait:R[EventFd]⇝(Int×R[EventFd]) }

Σ_sync  = { SpinLock:Unit⇝Unit, SpinUnlock:Unit⇝Unit,
            SpinTry:Unit⇝Bool, Pause:Int⇝Unit }

Σ_sess  = { Send[τ]:τ⇝Unit, Recv[τ]:Unit⇝τ, Close:Unit⇝Unit,
            SelectL:Unit⇝Unit, SelectR:Unit⇝Unit,
            Offer:Unit⇝(Unit+Unit) }

Σ_state = { Get[τ]:Unit⇝τ, Put[τ]:τ⇝Unit }

Σ_error = { Throw[τ_e]:τ_e⇝⊥ }

Σ_copy  = { Copy:(Writer×Reader)⇝(Int×Outcome[τ_e]),
            CopyN:(Writer×Reader×Int)⇝(Int×Outcome[τ_e]),
            Tee:(Reader×Writer)⇝Reader }

Σ_cove  = { Ask[τ_c]:Unit⇝τ_c }

Σ_proactor = { Submit:Op⇝R[Token[Ring]],
               Poll:R[Ring]⇝(R[Ring]×Shadow[Ring]),
               Yield:Unit⇝Unit }

Outcome[τ_e] = { ok, wouldBlock, errMore } ∪ { fail(e) | e : τ_e }
```

Signature parameters are formed before row construction. `Σ_iox` requires
`un(τ_a)`, `Σ_state` requires `un(τ)`, `Σ_error` and `Σ_copy` require
`un(τ_e)`, and `Σ_cove` requires `un(τ_c)`. Session payloads may be affine or
linear only through the explicit delegation ledger below.

Rows classify operations; they do not own resources. Any signature mentioning
`R[κ]` describes how an operation transforms owned capabilities in `Θ`: acquire
extends `Θ`, release contracts `Θ`, thread-through preserves it modulo
reordering, and observation returns `Shadow[κ]` without changing ownership.

Resource-bearing operations have a total ownership ledger:

```text
SessionOps = {sess::Send[τ], sess::Recv[τ], sess::Close,
              sess::SelectL, sess::SelectR, sess::Offer}

resourceFlow(op) = (thread, fresh, consume, conditional, delegate)
resultResources(op) = {x:R[κ] | x occurs in result(op)}
resident(Θ) = {x:R[κ] | x:R[κ]∈Θ}
level(resourceFlow,resultResources,resident)=Meta_K

p_i = ith resource occurrence in the operation parameter, left to right
r_i = ith resource occurrence in the operation result, left to right
t(p_i→r_j) = thread the same lineage
f(r_j) = create one fresh lineage
c(p_i) = consume one lineage
d_out(p_i) / d_in(r_j) = session delegation out / in

resourceFlow(fd::Open)        = f(r₁)
resourceFlow(fd::Close)       = c(p₁)
resourceFlow(fd::Dup)         = t(p₁→r₁) + f(r₂)
resourceFlow(fd::SetNonblock) = t(p₁→r₁)
resourceFlow(fd::SetCloexec)  = t(p₁→r₁)

resourceFlow(io::{Read,Write,Readv,Writev,Preadv,Pwritev})
  = t(p₁→r₁) + t(p₂→r₂)

resourceFlow(sock::Socket)   = f(r₁)
resourceFlow(sock::Close)    = c(p₁)
resourceFlow(sock::{Bind,Listen,Connect,Shutdown}) = t(p₁→r₁)
resourceFlow(sock::{Accept,Accept4}) = t(p₁→r₁) + f(r₂)
resourceFlow(sock::{Send,Recv,Sendmsg,Recvmsg})
  = t(p₁→r₁) + t(p₂→r₂)

resourceFlow(ring::RingSubmit) = t(p₁→r₁) + c(p₂) + f(r₂)
resourceFlow(ring::RingComplete) =
  t(p₁→r₁) + t(p₂→r₂)
  + conditional(
      c(p₃) when terminalCQE(r,p₃,obs,ρ,Π,Φ),
      t(p₃→r₃) when matchedPending(p₃,obs)
        ∧ ¬terminalCQE(r,p₃,obs,ρ,Π,Φ))
resourceFlow(ring::RingCancel) =
  t(p₁→r₁) + c(p₂) + t(p₃→r₂) + f(r₃)
resourceFlow(ring::RingTimeout) = t(p₁→r₁) + c(p₂) + f(r₂)
resourceFlow(ring::RingPollAdd) =
  t(p₁→r₁) + c(p₂) + t(p₃→r₃) + f(r₂)
resourceFlow(ring::RingPollRemove) =
  t(p₁→r₁) + c(p₂) + t(p₃→r₂) + f(r₃)

resourceFlow(buf::{BufAlloc,PoolGet}) = f(r₁)
resourceFlow(buf::{BufFree,PoolPut})  = c(p₁)
resourceFlow(timer::{TimerArm,TimerDisarm,TimerWait}) = t(p₁→r₁)
resourceFlow(event::{EventSignal,EventWait}) = t(p₁→r₁)
resourceFlow(proactor::Submit) = f(r₁)
resourceFlow(proactor::Poll)   = t(p₁→r₁)

resourceFlow(sess::Send[τ]) = ⊎ᵢ d_out(p_i) for every R[κ] in τ
resourceFlow(sess::Recv[τ]) = ⊎ⱼ d_in(r_j)  for every R[κ] in τ
resourceFlow(sess::{Close,SelectL,SelectR,Offer}) = identity
resourceFlow(op) = identity
  when no R[κ] occurs in param(op) or result(op)

opStep(op,v,Θ_r,Θ') iff
  Θ' = Θ_r
  ∧ resourceFlow(op) accounts exactly once for every R[κ] occurrence
      in param(op) and result(op)
  ∧ resultResources(op) ∩ resident(Θ') = ∅
```

`Θ_r` is the residual row after typing the operation argument. `opStep`
preserves that row; parameter and result authorities remain carried by the
request and result while `resourceFlow` accounts their lineages. `thread`
returns the same authority lineage, `fresh` creates a disjoint new lineage,
`consume` removes a lineage, `conditional` names every outcome-indexed branch,
and `delegate` transfers authority through `sessionFlow`. No result resource
may also remain resident in `Θ'`. For `ring::RingComplete`, the admitted
conditional domain is `matchedPending(p₃,obs)`: `terminalCQE` consumes `p₃`,
and its nonterminal complement threads `p₃` to `r₃`. A raw unmatched CQE is
runner evidence only, not a `ring::RingComplete` result.
