import Proof.Audit
import Routes

/-! Capacity at every prefix of the actual linked history. -/
open Koto.Port Koto.Port.Transport

namespace Provision

def slots (n : Nat) : Option Nat := do
  let p ← program routing rows
  let s ← run p (start p) (wire.take n)
  return Capacity.minimum p s (Cut.positions rows)

/-- Replay ensures the target is reachable. For the same remaining role
word, the computed peak is attained with every inherited loan intact. -/
theorem exact_slots (n limit : Nat) :
    ∃ p s t, program routing rows = some p ∧ run p (start p) (wire.take n) = some s ∧
      run p s (wire.drop n) = some t ∧
      (∃ es u, Capacity.resume p s ((wire.drop n).filterMap observe) = some (es,u) ∧
        run p s es = some u ∧ view u = view t ∧ u.loans = s.loans ∧ slots n = some u.peak) ∧
      ((∃ es u, run p s es = some u ∧ es.filterMap observe = (wire.drop n).filterMap observe ∧
        view u = view t ∧ u.loans = s.loans ∧ u.peak ≤ limit) ↔
        ∃ m, slots n = some m ∧ m ≤ limit) := by
  obtain ⟨t,ok⟩ := Option.isSome_iff_exists.mp transported
  have target := (Transport.exact ok).1
  simp only [replay, bind, Option.bind_eq_some_iff] at ok
  obtain ⟨p,hp,u,runAll,_,_,eq⟩ := ok
  cases eq
  rw [← List.take_append_drop n wire, Transport.append] at runAll
  obtain ⟨s,left,right⟩ := Option.bind_eq_some_iff.mp runAll
  have auth := (erase_run (by simp [authentic,Transport.start]) left).1
  have play := (erase_run auth right).2
  obtain ⟨es,v,planned,same⟩ := Capacity.total left play
  obtain ⟨path,_,loans,peak,_⟩ := Capacity.resume_optimal left planned
  have pos : v.pc = t.pc := congrArg View.pc same
  refine ⟨p,s,t,hp,left,right,⟨es,v,planned,path,same,loans,?_⟩,?_⟩
  · simp [slots,hp,left,peak,pos,target]
  · rw [Capacity.minimum_iff left play]
    simp [slots,hp,left,view,target]

/-- The reply is in flight at step eleven. The next event reports loss.
Both cuts have the same logical future and one outstanding physical loan. -/
theorem reply : slots 11 = some 1 ∧ slots 12 = some 2 := by decide

#koto_audit exact_slots
#koto_audit reply

end Provision
