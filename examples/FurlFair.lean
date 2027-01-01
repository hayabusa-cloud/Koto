import FurlLive

/-! Weak fairness for logical obligations. No physical port has to
remain fixed through a reconfiguration. All assertions are over an
unbounded sequence of cuts. Idle and unrelated steps are permitted. -/
namespace Koto.FurlFair
open FurlFlow FurlHead FurlQueue

variable {P X : Type}
structure Site (P X : Type) where
  f : Flow
  p : Nat → P
  watch : Nat → P → Prop
  word : Nat → X
  cut : Cut
  queue : FIFO P X
  cap : P → Nat
  safe : Safe f p watch
  rep : Rep f p word cut queue
  space : ∀ r, 0 < cap r

def due (s : Site P X) (i : Nat) :=
  Can s.f s.cut i ∧ (s.queue (s.p i)).length < s.cap (s.p i)

def readable (s : Site P X) (i : Nat) :=
  s.cut.next = i ∧ ∃ r v vs, s.watch i r ∧ s.queue r = v :: vs

structure Fair (a : Nat → Site P X) : Prop where
  past : ∀ t u, t ≤ u → (a t).cut.next ≤ (a u).cut.next
  sent : ∀ i t u, t ≤ u → (a t).cut.sent i → (a u).cut.sent i
  issue : ∀ i t, (∀ u, t ≤ u → due (a u) i) → ∃ u, t ≤ u ∧ (a u).cut.sent i
  read : ∀ i t, (∀ u, t ≤ u → readable (a u) i) → ∃ u, t ≤ u ∧ i < (a u).cut.next

variable [DecidableEq P]
theorem eventually (a : Nat → Site P X) (fair : Fair a) (n : Nat) :
    ∃ t, ∀ u, t ≤ u → n ≤ (a u).cut.next := by
  induction n with
  | zero => exact ⟨0,fun _ _ => Nat.zero_le _⟩
  | succ i ih =>
    obtain ⟨t,h⟩ := ih
    by_cases ex : ∃ u, t ≤ u ∧ i < (a u).cut.next
    · obtain ⟨u,_,l⟩ := ex
      exact ⟨u,fun j k => Nat.le_trans l (fair.past _ _ k)⟩
    have stuck (u) (l : t ≤ u) : (a u).cut.next = i :=
      Nat.le_antisymm (Nat.le_of_not_gt (fun gt => ex ⟨u,l,gt⟩)) (h u l)
    have post : ∃ s, t ≤ s ∧ (a s).cut.sent i := by
      by_cases b : ∃ s, t ≤ s ∧ (a s).cut.sent i
      · exact b
      apply fair.issue i t
      intro u l
      have no : ¬ (a u).cut.sent (a u).cut.next := by
        rw [stuck u l]
        exact fun e => b ⟨u,l,e⟩
      obtain ⟨z,m⟩ := room (a u).safe (a u).rep no
      rw [← stuck u l]
      exact ⟨m,by rw [z]; exact (a u).space _⟩
    obtain ⟨s,le,m⟩ := post
    have active : ∀ u, s ≤ u → readable (a u) i := by
      intro u l
      have e := stuck u (Nat.le_trans le l)
      refine ⟨e,?_⟩
      rw [← e]
      exact (ready (a u).safe (a u).rep).mp (by rw [e]; exact fair.sent _ _ _ l m)
    obtain ⟨u,v,r⟩ := fair.read i s active
    exact False.elim (ex ⟨u,Nat.le_trans le v,r⟩)

end Koto.FurlFair
