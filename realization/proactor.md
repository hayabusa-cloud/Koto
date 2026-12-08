# Koto Proactor Abstraction

These [inverse target mappings](abstraction.md) apply when an operation is submitted or suspended.

## Accounting for a submission

The inverse of `takt.Exec` is the execution described by `ExecRealization_Ω`.
If submission fails, the adapter must account for its suspension exactly
once. Resuming a nonidentity session action excludes `errMore`. Aborting a
nonidentity session obligation requires both a `SessionAbortWitness` and
the manifest-specific `abortWitness_{Ω,𝓗}`. Completion memory must refine
`Μ`, with ownership and terminality justified at the host boundary.

## XI.5  Proactor Abstraction

```text
⟦takt.Exec(d,m)⟧⁻¹ = ExecRealization_Ω(D_m,d)                  (AP-EXEC)
⟦decodeStep_Ω(takt.Step(m))⟧⁻¹
                                  = stepObserve((),⟦m⟧⁻¹)       (AP-STEP)
⟦takt.AdvanceSuspension(d,s)⟧⁻¹
                                  = advanceFrontier_Ω(⟦d⟧⁻¹,⟦s⟧⁻¹)
                                                                    (AP-ADVANCE)
⟦l.SubmitExpr(m)⟧⁻¹             = submitFrontier_Ω(
                                     l,stepObserve((),⟦m⟧⁻¹))
                                                                    (AP-SUBMIT)

advanceFrontier_Ω(d,s) : Frontier[Unit,τ_a;Δ] × Outcome[HostError]
  dispatch(d,request(s))=(v,err) ∧ fromError_Ω(err)=ok
      ∧ v:result(op(s))
    ⇒ frontier = decodeStep_Ω(resume(s,v))
       ∧ ctrl = ok                                      (AP-ADV-PROGRESS)
  dispatch(d,request(s))=(v,err) ∧ fromError_Ω(err)=errMore
      ∧ v:result(op(s)) ∧ actionSessCap(s)=id_Σ
    ⇒ frontier = decodeStep_Ω(resume(s,v))
       ∧ ctrl = errMore                                 (AP-ADV-MORE)
  dispatch(d,request(s))=(v,err) ∧ fromError_Ω(err)=wouldBlock
    ⇒ frontier = suspend(s) ∧ ctrl = wouldBlock        (AP-ADV-WB)
  dispatch(d,request(s))=(v,err) ∧ fromError_Ω(err)=fail x
    ⇒ frontier = suspend(s) ∧ ctrl = fail x            (AP-ADV-FAIL)

𝓗:HostManifest_K       WFHostManifest(𝓗)
takt.Exec(d,m) ∈ recognizedGo(Ω,𝓗)
D_m : Γ | Θ ⊢ ⟦m⟧⁻¹ @ r : Eff[τ] | Δ_m ▷ Θ'
        ; χ ; (Σ₀⇒Σ₁) ; Μ ; Φ ; Π
D_d : DispatcherInterpretation_Ω(D_m,d)
dom(Δ_m)∩SessionOps ≠ ∅
──────────────────────────────────────────────────────────── (AP-EXEC-SESSION-ADM)
errMore ∉ {fromError_Ω(err) |
             ∃s∈Reach(D_m),v. op(s)∈dom(Δ_m)∩SessionOps
               ∧ dispatch(d,request(s))=(v,err)}

𝓗:HostManifest_K       WFHostManifest(𝓗)
takt.AdvanceSuspension(d,s) ∈ recognizedGo(Ω,𝓗)
actionSessCap(s)≠id_Σ
────────────────────────────────────────────────────── (AP-ADV-SESSION-ADM)
errMore ∉ {fromError_Ω(err) | ∃v. dispatch(d,request(s))=(v,err)}

submitDiscard_{Ω,𝓗}(s,x;Φ,Π) iff
  WFHostManifest(𝓗)
  ∧ (
  (discardAdmissible(s) ∧ discard(s))
  ∨ ∃d,ψ,Σᵢ,Σₒ,Θᵢ,Θₒ,Θ'.
      suspCap(s)=Θᵢ⇒Θₒ
      ∧ actionSessCap(s)=ψ
      ∧ suspSessCap(s)=Σᵢ⇒Σₒ
      ∧ sessionAbort(d;Σᵢ,Θᵢ,Φ,Π;Θ')
      ∧ abortWitness_{Ω,𝓗}(d,x)
      ∧ discard_d(s))

z_Ω[A]=*new(⟦A⟧_T) : Target_K

⟨l,done(a,completed(c))⟩ ⇓submit ⟨l,a,true,ok⟩            (AP-SUBMIT-DONE)
⟨l,suspend(s)⟩ ⇓submit ⟨l[tok↦s],z_Ω[A],false,ok⟩
  when backendSubmit(l,request(s))=tok ∧ storeFresh(l,tok,s) (AP-SUBMIT-PEND)
⟨l,suspend(s)⟩ ⇓submit ⟨l,z_Ω[A],false,fail x⟩
  when backendSubmit(l,request(s))=fail x
     ∧ submitDiscard_{Ω,𝓗}(s,x;Φ,Π)
                                                        (AP-SUBMIT-FAIL)
  or backendSubmit(l,request(s))=tok ∧ ¬storeFresh(l,tok,s)
     ∧ x=ErrLiveTokenReuse
     ∧ submitDiscard_{Ω,𝓗}(s,x;Φ,Π) ∧ poison(l,x)
```

`z_Ω[A]` is a target-only zero placeholder in a result slot whose returned
completion flag is false. It has no source inverse and cannot be observed as a
completed result.

`submitFrontier_Ω` transfers without resuming: fresh-token success stores the
affine suspension; failure uses either identity resource/action/tail discard or
a named session-abort disposition; only completion resumes it. `fail x` alone
is not a disposition. False branches ignore target-only `z_Ω[A]`.

`takt.Exec` is a target realization record, never a source generic handler.
It and `takt.AdvanceSuspension` resume on `errMore`, so their inverses are
admissible for a nonidentity session action only when the selected dispatcher
profile excludes `errMore` for that action. The stored
tail is checked separately by `suspSessCap`; an identity composite cannot mask
a nonidentity action. Otherwise the target fragment is outside
`recognizedGo(Ω,𝓗)` under the same explicit `WFHostManifest(𝓗)`; endpoint
progress cannot silently
advance `Σ`.

Concrete `takt.CompletionMemory` providers reconstruct `Μ` and any visible
§V.5 realization judgment, never an effect row, user capability, or modality.
