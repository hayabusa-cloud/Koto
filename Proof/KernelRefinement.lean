import Proof.KernelCompile

/-! A prefix can start in open source code, take any number of steps and
    install a finite residual. Replay the observable effects of the target
    in that very source semantics, through arbitrary layout changes. -/
namespace Koto.Kernel
open Installed (Slots Host view replay)
open EndpointTarget (table)
open BranchExecution (Event)
open StagedExecution (Contract Live)
variable {V W : Type} {I : Interface V} {P : Program V} {g : Gate V W}
  {slots : Slots} {loans : Lifetime.Loans} {ambient : W → Prop} {c : Contract}
  {κ : Codec V} {b : Branch.Program} {t : Clock W} {h : Host}

theorem reflect_trace (agree : κ.agrees P) (run : BranchExecution.Run loans s es u) :
    ∃ ls, Run P g loans ⟨.active (expand κ s.source.program),t,view s⟩ ls
        ⟨.active (expand κ u.source.program),t,view u⟩ ∧
      ls.flatMap Label.events = es ∧ (ls.map Label.spent).sum = 0 := by
  induction run with
  | nil => exact ⟨[],.nil,rfl,rfl⟩
  | cons step _ ih =>
    obtain ⟨a,one,ea,ca⟩ := reflect_event (g := g) (t := t) agree step
    obtain ⟨b,tail,eb,cb⟩ := ih
    exact ⟨_,one.append tail,by simp [ea,eb],by simp [ca,cb]⟩

variable {Op : Type} {Answer : Op → Type} {X : Type}
  {body : StagedExecution.Body Op Answer X}

/-- The runtime trace contains only table lookups, host transitions
    and checked replacements. Recover both a source trace and the exact
    unguarded dispatch count on the original layout. -/
theorem refinement (agree : κ.agrees P)
    (ok : Safe I ambient slots loans c.input.owned (κ.port d c.output)
      ⟨.active (expand κ b),t,h⟩)
    (code : Branch.matchCode graph pc b = true)
    (runtime : StagedExecution.Run body slots loans (.running graph pc h) es
      (.running fresh dst j)) :
    ∃ rest ls,
      Run P g loans ⟨.active (expand κ b),t,h⟩ ls
        ⟨.active (expand κ rest.source.program),t,j⟩ ∧
      ls.flatMap Label.events = es ∧ (ls.map Label.spent).sum = 0 ∧
      Live slots loans c fresh dst j rest ∧
      Installed.Progress loans slots (table fresh) dst j c.output ∧
      ∃ original, Installed.dispatch (table graph) pc (es.flatMap Event.replies) =
        some (original,(es.flatMap Event.replies).length) ∧
        Branch.Represents graph original rest.source.program := by
  obtain ⟨s,live⟩ := install (c := c) (κ := κ) (d := d) ok code
  obtain ⟨_,_,_,rest,eq,trace,last⟩ := StagedExecution.running_trace live runtime
  cases eq
  obtain ⟨ls,source,events,credit⟩ := reflect_trace (t := t) (g := g) agree trace
  rw [live.2.1,last.2.1] at source
  obtain ⟨_,orig,drive,ready⟩ := Installed.project live.1 trace
  have progress := Installed.progress (loans := loans) last.1 (last.2.1.symm ▸ last.2.2.2.1)
  rw [last.2.1] at progress
  exact ⟨rest,ls,source,events,credit,last,progress,orig,Installed.erase_guards drive,ready.2.2⟩

/-- Start from a source typing and the original inventory. Installation
    can happen with live loans. No residual typing, endpoint acceptance,
    physical invariant at the cut or trace witness is assumed. -/
theorem end_to_end (checked : Checked I P) (gate : g.Valid I ambient)
    (world : ambient start.world) (wf : c.input.WF) (fits : Installed.fits slots c.input.owned)
    (typed : Typed I [] d c.input p (κ.port d c.output).result c.output.state)
    (pre : Run P g loans ⟨.active p,start,⟨c.input.owned,{}⟩⟩ before
      ⟨.active (expand κ b),t,h⟩)
    (agree : κ.agrees P) (code : Branch.matchCode graph pc b = true)
    (runtime : StagedExecution.Run body slots loans (.running graph pc h) es
      (.running fresh dst j)) :
    ∃ rest ls, Run P g loans ⟨.active p,start,⟨c.input.owned,{}⟩⟩ (before ++ ls)
        ⟨.active (expand κ rest.source.program),t,j⟩ ∧
      ls.flatMap Label.events = es ∧
      replay loans ⟨c.input.owned,{}⟩ (before.flatMap Label.events ++ es) = some j ∧
      Live slots loans c fresh dst j rest ∧
      Safe I ambient slots loans c.input.owned (κ.port d c.output)
        ⟨.active (expand κ rest.source.program),t,j⟩ ∧
      Installed.Progress loans slots (table fresh) dst j c.output ∧
      ∃ original, Installed.dispatch (table graph) pc (es.flatMap Event.replies) =
        some (original,(es.flatMap Event.replies).length) ∧
        Branch.Represents graph original rest.source.program := by
  have ok := (execution (Z := κ.port d c.output) checked gate world wf fits typed pre).1
  obtain ⟨rest,ls,post,events,_,live,progress,cost⟩ :=
    refinement (c := c) (d := d) (g := g) agree ok code runtime
  have all := pre.append post
  have replayed := all.account.2.2
  rw [List.flatMap_append,events] at replayed
  exact ⟨rest,ls,all,events,replayed,live,post.preserves checked gate ok,progress,cost⟩

end Koto.Kernel
