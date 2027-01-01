import SkiffGuard

namespace Koto.Skiff
variable {E K : Type} {R : Order E} {A : Permit E} {u : Nat → Mark E}

structure Protocol (R : Order E) where
  watch : E → List E
  before : ∀ x y, y ∈ watch x → strict R x y
  enough : ∀ x, Enough R x (fun y => y ∈ watch x)

def protocol [BEq E] [LawfulBEq E] (ce : Braid.Cover E) (ck : Braid.Cover K)
    (d : Law E K) (r : E → E → Bool) (h : ∀ x, sufficient ce ck d x (r x) = true) :
    Protocol (close (need d)) where
  watch x := flags ce ck d x (r x)
  before x y t := (priorSpec _ _ _ _ _).mp (Bool.and_eq_true_iff.mp (List.mem_filter.mp t).2).2
  enough x z t := by
    obtain ⟨y,m,b,f⟩ := (sufficientSpec ce ck d x _).mp (h x) z t
    exact ⟨y,List.mem_filter.mpr ⟨ce.full _,Bool.and_eq_true_iff.mpr
      ⟨m,(priorSpec _ _ _ _ _).mpr b⟩⟩,b,f⟩

variable (q : Protocol R)

theorem safeNotice {v : Mark E} {x : E} (state : E → Bool)
    (c : Cut R v) (l : Live R A x)
    (ack : ∀ y ∈ q.watch x, state y = true → v y)
    (ready : (test state (q.watch x)).1 = true) :
    Step R A v (SumOf v (Together R x)) := by
  apply (enabled l c).mpr
  apply (guard _ (q.enough x) c).mp
  exact fun y a => ack _ a.2 ((scan _ _).2.mp ready y a.2)

/-- Reports can arrive at different times. A worker taking infinitely
many opportunities need only act on a continuously enabled local guard. -/
structure Reliable (A : Permit E) (u : Nat → Mark E) (flagsAt : Nat → E → E → Bool) : Prop where
  eventually : ∀ x y, y ∈ q.watch x → limit u y →
    ∃ k, ∀ n, k ≤ n → flagsAt n x y = true
  fair : ∀ x, Live R A x →
    (∃ k, ∀ n, k ≤ n → (test (flagsAt n x) (q.watch x)).1 = true) → limit u x

theorem delivered (s : Schedule R A u) {flagsAt : Nat → E → E → Bool}
    (r : Reliable q A u flagsAt) : ∀ x, limit u x ↔ Live R A x := by
  apply (completion s).mp
  intro x l n t
  apply r.fair x l
  have aux (j : List E) (sub : ∀ y ∈ j, y ∈ q.watch x) :
      ∃ k, ∀ m, k ≤ m → ∀ y ∈ j, flagsAt m x y = true := by
    induction j with
    | nil => exact ⟨0,by simp⟩
    | cons y j ih =>
      have e := sub y List.mem_cons_self
      obtain ⟨a,h⟩ := r.eventually x y e ⟨n,t y (q.before x y e)⟩
      obtain ⟨b,f⟩ := ih (fun z i => sub z (.tail _ i))
      refine ⟨max a b,?_⟩
      intro m bound z w
      rcases List.mem_cons.mp w with rfl|w
      · exact h m (Nat.le_trans (Nat.le_max_left _ _) bound)
      exact f m (Nat.le_trans (Nat.le_max_right _ _) bound) z w
  obtain ⟨k,b⟩ := aux (q.watch x) (fun _ p => p)
  exact ⟨k,fun m g => (scan _ _).2.mpr (b m g)⟩

end Koto.Skiff
