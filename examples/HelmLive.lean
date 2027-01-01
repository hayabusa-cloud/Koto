import HelmJoin

/-! Contracts here are positive finite tests on an ongoing application.
Any one witness suffices. Reconfiguration can replace the entire rest
of the computation, including the set of actions that will realize it. -/
namespace Koto.HelmLive
open HelmHead HelmTrace HelmJoin

variable {I O S : Type}

structure Test (I O : Type) where
  met : List (I × O) → Prop
  stable : ∀ {xs ys}, Shuffle xs ys → met xs → met ys
  later : ∀ {xs}, met xs → ∀ ys, met (xs ++ ys)

def Within (c : Test I O) (f : Code I O S) (s : S) (h : List (I × O)) (n : Nat) :=
  ∃ xs t, Run f s xs t ∧ c.met (h ++ xs) ∧ xs.length ≤ n

variable {c : Test I O} {f : Code I O S} {s t u : S} {h xs ys : List (I × O)} {n : Nat}

theorem lift (goal : c.met (h ++ xs)) {rs qs} (sh : Shuffle (ys ++ rs) (xs ++ qs)) :
    c.met (h ++ ys ++ rs) := by
  have a := c.later goal qs
  rw [List.append_assoc] at a ⊢
  exact c.stable (left h (reverse sh)) a

theorem preserve (law : Laws f) (possible : Within c f s h n) (run : Run f s ys u) :
    Within c f u (h ++ ys) n := by
  obtain ⟨_,_,w,p,l⟩ := possible
  obtain ⟨_,_,_,r,_,q,k⟩ := join law w run
  exact ⟨_,_,r,lift p q,Nat.le_trans k l⟩

/-- Service of one required site suffices. None of the other sites
or private messages of the old witness have to survive a switch. -/
theorem reduce (law : Laws f) (possible : Within c f s h (n+1)) (pending : ¬ c.met h) :
    ∃ i a v, f s i = .fire a v ∧ ∀ ys u, Run f s ys u → Hits i ys →
      Within c f u (h ++ ys) n := by
  obtain ⟨xs,t,w,p,l⟩ := possible
  cases w with
  | nil => exact False.elim (pending (by simpa using p))
  | cons step tail =>
    refine ⟨_,_,_,step,?_⟩
    intro ys u e m
    obtain ⟨_,_,_,r,_,q,k⟩ := shrink law step tail e m
    exact ⟨_,_,r,lift p q,Nat.le_trans k (Nat.le_of_succ_le_succ l)⟩

structure Stream (f : Code I O S) where
  state : Nat → S
  history : Nat → List (I × O)
  segment : ∀ k l, k ≤ l → ∃ ys, Run f (state k) ys (state l) ∧ history l = history k ++ ys

/-- By persistence, an enabled offer remains enabled up to its own
step. There is no bound on the scheduling delay. -/
def Fair (a : Stream f) := ∀ k i b t, f (a.state k) i = .fire b t →
  ∃ l ys, k ≤ l ∧ Run f (a.state k) ys (a.state l) ∧
    a.history l = a.history k ++ ys ∧ Hits i ys

theorem zero (p : Within c f s h 0) : c.met h := by
  obtain ⟨xs,_,_,g,l⟩ := p
  have eq : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
  simpa [eq] using g

theorem eventual (law : Laws f) (a : Stream f) (fair : Fair a) (k : Nat) :
    (∃ n, Within c f (a.state k) (a.history k) n) ↔
    ∃ l, k ≤ l ∧ c.met (a.history l) := by
  constructor
  · rintro ⟨n,h⟩
    induction n generalizing k with
    | zero => exact ⟨k,Nat.le_refl _,zero h⟩
    | succ n ih =>
      by_cases done : c.met (a.history k)
      · exact ⟨k,Nat.le_refl _,done⟩
      obtain ⟨i,b,t,r,m⟩ := reduce law h done
      obtain ⟨l,ys,e,g,v,y⟩ := fair _ _ _ _ r
      obtain ⟨z,lz,p⟩ := ih l (by rw [v]; exact m ys _ g y)
      exact ⟨z,Nat.le_trans e lz,p⟩
  rintro ⟨l,kl,p⟩
  obtain ⟨ys,r,v⟩ := a.segment k l kl
  exact ⟨_,ys,_,r,v ▸ p,Nat.le_refl _⟩

end Koto.HelmLive
