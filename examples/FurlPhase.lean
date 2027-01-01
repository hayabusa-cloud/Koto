import FurlGraph

/-! A positive decision entails every earlier receipt. The other
writer may pass it, and orders its own offers. A toggle suffices. -/
namespace Koto.FurlPhase
open FurlFlow FurlHead

variable (b : Nat → Bool)
def paid (i j : Nat) : Prop := ∃ k, i < k ∧ k ≤ j ∧ b k = true

def flow : Flow where
  paid := paid b
  issued i j := (i < j ∧ b i = false) ∨ paid b i j
  back := by
    rintro i j (⟨h,_⟩|⟨k,h,t,_⟩)
    · exact h
    omega
  post := .inr
  trans := by
    rintro i j k h e
    have jk : j < k := by rcases e with ⟨_,_⟩|⟨_,_,_,_⟩ <;> omega
    rcases h with ⟨lt,x⟩|⟨r,l,t,x⟩
    · exact .inl ⟨Nat.lt_trans lt jk,x⟩
    exact .inr ⟨r,l,by omega,x⟩
  carry := by
    rintro i j k ⟨r,l,t,x⟩ e
    exact ⟨r,l,by rcases e with ⟨_,_⟩|⟨_,_,_,_⟩ <;> omega,x⟩
  past := by
    rintro i j k le ⟨r,l,t,x⟩
    exact ⟨r,by omega,t,x⟩

def phase : Nat → Bool
  | 0 => false
  | i+1 => if b i then !(phase i) else phase i

theorem localPhase (d : Nat → Bool) (i : Nat) (h : ∀ k, k < i → b k = d k) :
    phase b i = phase d i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [phase,phase,h i (by omega),ih (fun k l => h k (by omega))]

theorem interval {i j} (lt : i < j) (h : ¬ paid b i j) :
    phase b j = if b i then !(phase b i) else phase b i := by
  induction j with
  | zero => omega
  | succ j ih =>
    rw [phase]
    by_cases e : i = j
    · rw [e]
    have neg : b j ≠ true := fun t => h ⟨j,by omega,by omega,t⟩
    rw [ite_eq_right neg]
    exact ih (by omega) (fun ⟨k,a,c,d⟩ => h ⟨k,a,by omega,d⟩)

/- The ordinary case can only use the current port. A barrier
may also use any of the common ports, including none at all. -/
variable {P : Type} (pick : Bool → P) (listen : Bool → P → Prop) (p : Nat → P)
theorem protect (apart : ∀ a, ¬ listen a (pick (!a)))
    (ordinary : ∀ i, b i = false → p i = pick (phase b i))
    (heard : ∀ i, listen (phase b i) (p i)) :
    Safe (flow b) p (fun i => listen (phase b i)) := by
  refine ⟨heard,?_⟩
  intro i j lt w
  by_cases h : paid b i j
  · exact .inl h
  have o : b j = false := Bool.eq_false_iff.mpr (fun t => h ⟨j,lt,Nat.le_refl _,t⟩)
  have e := ordinary j o
  rw [interval b lt h] at e
  cases hi : b i with
  | false =>
    simp only [hi,Bool.false_eq_true,ite_false] at e
    exact .inr ⟨.inl ⟨lt,hi⟩,(ordinary i hi).trans e.symm⟩
  | true =>
    rw [hi,ite_eq_left rfl] at e
    exact False.elim (apart _ (e ▸ w))

def port (a turn : Bool) : Nat := if turn then 2 else a.toNat
def accepts (a : Bool) (r : Nat) := r = a.toNat ∨ r = 2

theorem route : Safe (flow b) (fun i => port (phase b i) (b i))
    (fun i => accepts (phase b i)) := by
  apply protect b Bool.toNat
  · intro a
    cases a <;> simp [accepts]
  · intro i e
    simp [port,e]
  intro i
  cases b i <;> simp [accepts,port]

theorem decode (a turn : Bool) : decide (port a turn = 2) = turn := by
  cases a <;> cases turn <;> rfl

end Koto.FurlPhase
