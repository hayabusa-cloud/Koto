import Turns
import Delivery

/-! Use the same horizon for all three independently recorded players. -/
namespace MatchTurns
open Koto Role Role.Execution
open BranchExecution (Event)
open EndpointTarget (table)

/-- The keeper has committed only three actions. Its last wait is
    observable, so three instructions would still be too few. -/
theorem keeper (turns : Nat) :
    let s := logs 2
    let w := word s.member turns
    (∃ b last, View s.member.code 0 w b ∧
      BranchExecution.Run s.loans (state b w (Role.Execution.initial s.member.spec)) s.events last ∧
        Installed.view last = s.host) ↔ 2 ≤ turns := by
  let s := logs 2
  have ok : FIFO.Checked s.member := ⟨s.checked,by decide +kernel,s.directions⟩
  have entry := (Role.Execution.start (loans := s.loans) s.checked s.schema).1
  have limit : needed s.events ≤ (word s.member turns).length ↔ 2 ≤ turns := by
    rw [length_word,show needed s.events = 4 by decide +kernel,
      show s.member.slots.length = 2 by decide +kernel]
    omega
  constructor
  · rintro ⟨b,last,v,run,host⟩
    exact limit.mp (((v.exact s.slots).mp ⟨last,run,host⟩).1)
  · intro enough
    obtain ⟨b,v⟩ := unfoldTurns ok ⟨_,entry⟩ turns
    obtain ⟨_,_,_,run⟩ := v.replay (limit.mpr enough) s.driver s.owner
    exact ⟨b,_,v,run,rfl⟩

#print axioms keeper

variable {V W : Type} {P : Kernel.Program V} {codec : Kernel.Codec V}

/-- All three recordings, including the keeper's wait for the second
    verdict, fit in two turns. The initial program works for any prefix
    within its horizon, independently of this recorded choice of inputs. -/
theorem match_prefix (who : Fin files.size) (I : Kernel.Interface V) (d : Kernel.Row)
    (agree : codec.agrees P) (policy : Kernel.Gate V W) (now : Kernel.Clock W) :
    let s := logs who
    let w := word s.member 2
    ∃ b x rest ls,
      Kernel.Typed I [] d ⟨s.member.spec.owned,some (session w)⟩ (Kernel.expand codec b)
        (codec.port d ⟨.unit,⟨s.member.spec.owned,some .end⟩⟩).result
        ⟨s.member.spec.owned,some .end⟩ ∧
      View s.member.code s.pc rest x ∧
      Kernel.Run P policy s.loans
        ⟨.active (Kernel.expand codec b),now,Role.Execution.initial s.member.spec⟩ ls
        ⟨.active (Kernel.expand codec x),now,s.host⟩ ∧
      ls.flatMap Kernel.Label.events = s.events ∧ (ls.map Kernel.Label.spent).sum = 0 ∧
      Installed.dispatch (table s.member.code) 0 (s.events.flatMap Event.replies) =
        some (s.pc,(s.events.flatMap Event.replies).length) := by
  let s := logs who
  have total : ∀ i : Fin files.size, FIFO.noExit (logs i).member.code = true ∧
      needed (logs i).events ≤ (word (logs i).member 2).length := by decide +kernel
  have admitted : FIFO.Checked s.member := ⟨s.checked,(total who).1,s.directions⟩
  have entry := (Role.Execution.start (loans := s.loans) s.checked s.schema).1
  obtain ⟨b,v⟩ := unfoldTurns admitted ⟨_,entry⟩ 2
  obtain ⟨x,w,ls,h⟩ := v.kernel (gate := policy) (clock := now) agree (total who).2 s.driver s.owner
  exact ⟨b,x,w,ls,Kernel.expand_iff.mpr (v.typed _),h⟩

#print axioms match_prefix
end MatchTurns
