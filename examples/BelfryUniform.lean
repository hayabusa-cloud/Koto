import BelfryBudget

namespace Koto.Belfry.Scene
open Cairn
variable {F W X S V B : Type} (q : Scene F W X S V B)

def Replies (ws : List W) (p : Policy F) (f : S → Bool) (d : V → Bool → B) :=
  ∀ w ∈ ws, q.live p w →
    d (q.read.key p w) (value (fun x => f (q.issue.key p x)) (q.source w)) = q.answer w

theorem finitePath {l x y b} (t : Walk q.rule l x y b) :
    ∃ ws, ∀ p f d, q.Replies ws p f d → misses p l →
      let g := value (fun i => f (q.issue.key p i))
      g y = (g x ^^ b) := by
  induction t with
  | idle => exact ⟨[],by simp⟩
  | edge e =>
    cases e with
    | literal => exact ⟨[],fun _ _ _ _ _ => rfl⟩
    | same x y _ e =>
      refine ⟨[],fun p f _ _ u => ?_⟩
      simp [value,(q.issue.law p x y).mpr ⟨_,e,u⟩]
    | clash w z l e ne =>
      refine ⟨[w,z],fun p f d h u => ?_⟩
      obtain ⟨a,c⟩ := append.mp u
      let g := value (fun i => f (q.issue.key p i))
      have bad : g (q.source w) ≠ g (q.source z) := by
        intro k
        apply ne
        rw [← h w (by simp) (append.mp a).1,← h z (by simp) (append.mp a).2,
            (q.read.law p _ _).mpr ⟨l,e,c⟩]
        exact congrArg (d _) k
      change g (q.source z) = (g (q.source w) ^^ true)
      revert bad
      cases g (q.source w) <;> cases g (q.source z) <;> decide
  | back _ ih =>
    obtain ⟨ws,u⟩ := ih
    refine ⟨ws,fun p f d h m => ?_⟩
    dsimp only
    rw [u p f d h m]
    simp
  | step _ _ ih jh =>
    obtain ⟨us,u⟩ := ih
    obtain ⟨vs,v⟩ := jh
    refine ⟨us++vs,fun p f d h m => ?_⟩
    dsimp only
    rw [v p f d (fun w z => h w (List.mem_append_right _ z)) (append.mp m).2,
        u p f d (fun w z => h w (List.mem_append_left _ z)) (append.mp m).1,
        Bool.xor_assoc]

theorem witness {l : List F} (u : loss q.rule l) :
    ∃ ws, ∀ p f d, q.Replies ws p f d → ∃ a ∈ l, p a := by
  obtain ⟨i,h⟩ := u
  obtain ⟨ws,t⟩ := q.finitePath h
  refine ⟨ws,fun p f d v => ?_⟩
  apply Classical.byContradiction
  intro none
  have e := t p f d v (fun a m n => none ⟨a,m,n⟩)
  dsimp only at e
  cases b : value (fun x => f (q.issue.key p x)) i <;> simp [b] at e

/-- Different samples may use entirely unrelated channels and tables.
One deployment and one pair of local programs must serve all receipts. -/
theorem uniform [Inhabited B] (A : Policy F → Prop) (p : Policy F) (k : Nat) :
    (∃ t : List F, t.length ≤ k ∧ A (add p t) ∧ q.feasible (add p t)) ↔
    ∀ ws, ∃ t : List F, t.length ≤ k ∧ A (add p t) ∧ ∃ f d, q.Replies ws (add p t) f d := by
  classical
  constructor
  · rintro ⟨t,u,a,f,d,h⟩ ws
    exact ⟨t,u,a,f,d,fun w _ => h w⟩
  intro all
  suffices fits A p k (loss q.rule) by
    obtain ⟨t,u,a,h⟩ := this
    exact ⟨t,u,a,(q.criterion _).mpr h⟩
  apply (budget A p k _).mpr
  intro es
  let ws := fun l => if u : loss q.rule l then (q.witness u).choose else []
  obtain ⟨t,u,a,f,d,h⟩ := all (es.flatMap ws)
  refine ⟨t,u,a,?_⟩
  rintro l ⟨v,m⟩
  exact (q.witness v).choose_spec _ f d (fun w b =>
    h w (List.mem_flatMap.mpr ⟨l,m,by simpa [ws,v] using b⟩))

end Koto.Belfry.Scene
