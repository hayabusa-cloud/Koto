import FurlCause

/-! A converse for finite control. Assume the receiver updates a bit
from the decoded result. Even an emitter that knows the future cannot
make another transition function safe. The payload is arbitrary. -/
namespace Koto.FurlNormal
open FurlPhase FurlHead

variable {X P : Type}
abbrev History (X : Type) := Nat → Bool × X
abbrev Update (X : Type) := Bool → Bool × X → Bool

def state (step : Update X) (h : History X) : Nat → Bool
  | 0 => false
  | i+1 => step (state step h i) (h i)

def turns (h : History X) (i : Nat) := (h i).1

structure Receiver (X P : Type) where
  step : Update X
  watch : Bool → P → Prop
  emit : History X → Nat → P
  safe : ∀ h, Safe (flow (turns h)) (emit h) (fun i => watch (state step h i))

variable (c : Receiver X P)

theorem exclude (h : History X) (i j) (lt : i < j) (yes : turns h i = true)
    (tail : ∀ k, i < k → k ≤ j → turns h k = false) :
    ¬ c.watch (state c.step h i) (c.emit h j) := by
  have no : ¬ paid (turns h) i j := by
    rintro ⟨k,l,u,e⟩
    rw [tail k l u] at e
    contradiction
  intro w
  rcases (c.safe h).2 i j lt w with a|⟨(⟨_,e⟩|a),_⟩
  · exact no a
  · exact Bool.noConfusion (yes.symm.trans e)
  exact no a

theorem opposite (h : History X) (i j) (lt : i < j) (yes : turns h i = true)
    (tail : ∀ k, i < k → k ≤ j → turns h k = false) :
    state c.step h j = !(state c.step h i) := by
  have n : state c.step h i ≠ state c.step h j := by
    intro eq
    have m := exclude c h i j lt yes tail
    rw [eq] at m
    exact m ((c.safe h).1 j)
  cases a : state c.step h i <;> cases b : state c.step h j <;> simp_all

def trial (s : Bool) (x : X) : History X :=
  fun k => (decide (k ≤ s.toNat),x)

theorem start (x : X) : c.step false (true,x) = true :=
  opposite c (trial false x) 0 1 (by omega) rfl
    (fun k l _ => by simp [turns,trial]; omega)

theorem prior (s : Bool) (x : X) : state c.step (trial s x) s.toNat = s := by
  cases s
  · rfl
  exact start _ _

theorem after (s : Bool) (x : X) (j) (lt : s.toNat < j) :
    state c.step (trial s x) j = !s := by
  have e := opposite c (trial s x) s.toNat j lt
    (by simp [trial,turns]) (fun k l _ => by simp [trial,turns,l])
  rw [prior] at e
  exact e

theorem toggle (s : Bool) (x : X) : c.step s (true,x) = !s := by
  have e := after c s x _ (Nat.lt_succ_self _)
  simpa only [state,prior,trial,Nat.le_refl,decide_true] using e

theorem stay (s : Bool) (x : X) : c.step s (false,x) = s := by
  have e := after c (!s) x ((!s).toNat+1+1) (by omega)
  rw [state,after c (!s) x _ (by omega)] at e
  simpa [trial,Nat.not_succ_le_self] using e

theorem forced (s : Bool) (v : Bool × X) :
    c.step s v = if v.1 then !s else s := by
  rcases v with ⟨(_|_),x⟩
  · exact stay c _ _
  exact toggle c _ _

theorem normal (h : History X) (i) : state c.step h i = phase (turns h) i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [state,phase,forced,ih]; rfl

end Koto.FurlNormal
