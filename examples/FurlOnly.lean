import FurlNormal

/-! Uniqueness up to port renaming for the raw-word ABI. This part
requires a decoder whose entire local state is the same bit. -/
namespace Koto.FurlOnly
open FurlNormal FurlPhase

variable {P X : Type}
def Small (P : Type) := ∀ a b c : P, a ≠ b → a ≠ c → b ≠ c → ∀ d, d = a ∨ d = b ∨ d = c

structure Raw (X P : Type) extends Receiver X P where
  read : Bool → P → X → Bool
  exact : ∀ h i, read (state step h i) (emit h i) (h i).2 = turns h i

variable (c : Raw X P)
def Exclusive (s : Bool) (p : P) := c.watch s p ∧ ¬ c.watch (!s) p
def Common (p : P) := c.watch false p ∧ c.watch true p

theorem ordinary (s : Bool) (x : X) :
    ∃ p, Exclusive c s p ∧ c.read s p x = false := by
  let a := !s
  let i := a.toNat
  let h := trial a x
  have e : state c.step h (i+1) = s := by
    rw [after c.toReceiver a x _ (by omega)]
    exact Bool.not_not _
  have n := exclude c.toReceiver h i (i+1) (by omega)
    (by simp [turns,h,i,trial]) (fun k l _ => by simp [turns,h,trial,show a.toNat < k from l])
  have w := (c.safe h).1 (i+1)
  have r := c.exact h (i+1)
  change c.watch (state c.step h (i+1)) _ at w
  rw [e] at w r
  have eq : state c.step h i = !s := prior c.toReceiver _ x
  rw [eq] at n
  refine ⟨_,⟨w,n⟩,?_⟩
  simpa [h,trial,turns,i,Nat.not_succ_le_self] using r

theorem barrier (s : Bool) (x : X) : ∃ p, c.watch s p ∧ c.read s p x = true := by
  have e := prior c.toReceiver s x
  have w := (c.safe (trial s x)).1 s.toNat
  have r := c.exact (trial s x) s.toNat
  change c.watch (state c.step (trial s x) s.toNat) _ at w
  rw [e] at w r
  exact ⟨_,w,by simpa [trial,turns] using r⟩

theorem shape (small : Small P) (x : X) :
    ∃ a b d, Exclusive c false a ∧ Exclusive c true b ∧ Common c d ∧
      ∀ p, p = a ∨ p = b ∨ p = d := by
  obtain ⟨a,u,i⟩ := ordinary c false x
  obtain ⟨b,v,j⟩ := ordinary c true x
  obtain ⟨d,w,k⟩ := barrier c false x
  have ab : a ≠ b := fun e => u.2 (e.symm ▸ v.1)
  have ad : a ≠ d := fun e => Bool.noConfusion (i.symm.trans (e.symm ▸ k))
  have bd : b ≠ d := fun e => v.2 (e.symm ▸ w)
  have all := small a b d ab ad bd
  refine ⟨a,b,d,u,v,⟨w,?_⟩,all⟩
  obtain ⟨p,h,r⟩ := barrier c true x
  rcases all p with rfl|rfl|rfl
  · exact False.elim (u.2 h)
  · exact Bool.noConfusion (j.symm.trans r)
  exact h

theorem rigid (small : Small P) (x : X) :
    ∃ name : Nat → P, (∀ i j, i < 3 → j < 3 → name i = name j → i = j) ∧
    (∀ s p, c.watch s p ↔ p = name s.toNat ∨ p = name 2) ∧
    ∀ h i, c.emit h i = name (port (phase (turns h) i) (turns h i)) := by
  obtain ⟨a,b,d,u,v,w,all⟩ := shape c small x
  let name := fun n : Nat => if n = 0 then a else if n = 1 then b else d
  have ab : a ≠ b := fun e => u.2 (e.symm ▸ v.1)
  have ad : a ≠ d := fun e => u.2 (e.symm ▸ w.2)
  have bd : b ≠ d := fun e => v.2 (e.symm ▸ w.1)
  have watch (s : Bool) (p : P) : c.watch s p ↔ p = name s.toNat ∨ p = name 2 := by
    have na : ¬ c.watch true a := u.2
    have nb : ¬ c.watch false b := v.2
    cases s <;> rcases all p with rfl|rfl|rfl <;>
      simp [name,u.1,v.1,w.1,w.2,na,nb,ab,ad,bd,Ne.symm ab]
  have both (s : Bool) : c.watch s (name 2) := (watch _ _).mpr (.inr rfl)
  have stay (s : Bool) (y : X) : c.read s (name s.toNat) y = false := by
    obtain ⟨p,k,e⟩ := ordinary c s y
    rcases (watch _ _).mp k.1 with rfl|rfl
    · exact e
    exact False.elim (k.2 (both _))
  have yes (s : Bool) (y : X) : c.read s (name 2) y = true := by
    obtain ⟨p,k,e⟩ := barrier c s y
    rcases (watch _ _).mp k with rfl|rfl
    · exact Bool.noConfusion ((stay s y).symm.trans e)
    exact e
  refine ⟨name,?_,watch,?_⟩
  · intro i j hi hj e
    unfold name at e
    repeat' split at e
    all_goals first | omega | grind
  intro h i
  rw [← normal c.toReceiver h i]
  have e := c.exact h i
  rcases (watch _ _).mp ((c.safe h).1 i) with l|l
  · rw [l,stay] at e
    rw [l,port,← e]
    rfl
  rw [l,yes] at e
  rw [l,port,← e]
  rfl

end Koto.FurlOnly
