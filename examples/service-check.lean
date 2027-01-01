import Proof.Audit
import ServiceContext
import ServiceReceipts

namespace Koto.Examples.Service

open ServiceHandoff ServiceReceipts

-- Two owners announce the same action. One owes a save, the other a goal.
private def step : Edge Bool := fun _ _ => False
private def announce : Bool → Unit := fun _ => ()
private def verdict : Pay Bool Bool := fun s o => o = s

/-- Either verdict can be delivered in one activation. Even an arbitrarily
large deadline cannot make a single symbol preserve the promised verdict. -/
theorem decision {h q : Nat} (pos : 0 < h) :
    (∀ s, must step announce verdict (announce s) 1) ∧
      (Installed step announce verdict q h ↔ 2 ≤ q) := by
  have prompt (s) {n} (p : 0 < n) {B : Type} (k : Bool → B) : must step k verdict (k s) n := by
    cases n with
    | zero => contradiction
    | succ n => exact fun x _ => ⟨.inl ⟨x,rfl⟩,fun _ no => False.elim no⟩
  refine ⟨fun s => prompt s (by decide) announce,?_⟩
  constructor
  · rintro ⟨send,C,_,loc⟩
    have diff : send false ≠ send true := by
      intro eq
      have ok := (loc false false).mpr (.inl rfl)
      unfold ServicePath.key at ok
      rw [eq] at ok
      rcases (loc true false).mp ok with e|⟨_,no,_⟩
      · cases e
      exact no
    have := (send false).isLt
    have := (send true).isLt
    omega
  intro space
  let send (s : Bool) : Fin q := ⟨s.toNat,by cases s <;> simp <;> omega⟩
  refine ⟨send,fun z o => o.toNat = z.2.val,fun s => prompt s pos _,?_⟩
  intro s o
  cases s <;> cases o <;> simp [ServicePath.key,send,verdict,step]

end Koto.Examples.Service

#koto_audit Koto.ServiceHandoff.ranking
#koto_audit Koto.ServiceHandoff.total
#koto_audit Koto.ServiceHandoff.noInfinite
#koto_audit Koto.ServiceHandoff.sound
#koto_audit Koto.ServiceHandoff.realize
#koto_audit Koto.ServiceHandoff.bound
#koto_audit Koto.ServicePath.equivalence
#koto_audit Koto.ServicePath.composition
#koto_audit Koto.ServiceContext.distinguish
#koto_audit Koto.ServiceContext.contextual
#koto_audit Koto.ServiceReceipts.exactReceipts
#koto_audit Koto.ServiceReceipts.synthesis
#koto_audit Koto.ServiceReceipts.erase
#koto_audit Koto.ServiceReceipts.composition
#koto_audit Koto.Examples.Service.decision
