import PennonUnary

namespace Koto.Pennon
open Skiff Braid

/-- The distinguished port can move after any one of n independent
readers. Its first valid word must single out that reader. -/
def fan (n : Nat) : Plant (Option (Fin n)) (Option (Fin n)) where
  name := some
  ready
    | none, u => ∃ j, u (some j)
    | some _, _ => True
  mono := by
    intro i u v l t
    cases i with
    | none => obtain ⟨j,d⟩ := t; exact ⟨j,l _ d⟩
    | some => trivial

variable {n m : Nat} {u : Mark (Option (Fin n))}

theorem fanPast (h : (fan n).Public u) (d : u none) : ∃ j, u (some j) := by
  obtain ⟨v,g,rfl⟩ := h
  rw [identity (p := fan n) rfl] at d ⊢
  induction g with
  | stop => contradiction
  | @more s i _ r ih =>
    rcases d with rfl|p
    · obtain ⟨j,e⟩ := r
      exact ⟨_,Or.inr e⟩
    obtain ⟨j,e⟩ := ih p
    exact ⟨_,Or.inr e⟩

theorem fanWidth : Width (fan n).Public (Fin m) ↔ n ≤ m := by
  constructor
  · intro h
    have b : Block (fan n).Public none (empty _) := by
      refine ⟨(fan n).beginAt,id,fun g => ?_⟩
      obtain ⟨j,x⟩ := fanPast g (Or.inl rfl)
      simp [empty,add] at x
    obtain ⟨f,d⟩ := h _ _ b
    have covers (j : Fin n) : ∃ w, f w = some (some j) := by
      let t := add none (add (some j) (empty _))
      have r : (fan n).Public t :=
        ⟨t,.more (.more (.stop _) (show (fan n).ready (some j) (empty _) from trivial))
          (show (fan n).ready none (add (some j) (empty _)) from ⟨j,Or.inl rfl⟩),
          identity (p := fan n) rfl _⟩
      obtain ⟨w,i,k,g,z⟩ := d t r (Or.inl rfl)
      rcases z with e|(e|e)
      · exact (g (Or.inl e)).elim
      · exact ⟨w,e ▸ k⟩
      contradiction
    let g := fun w => (f w).join
    have z : ∀ i : Fin n, ∃ w, g w = some i := by
      intro i; obtain ⟨w,t⟩ := covers i
      exact ⟨w,by simp [g,t]⟩
    have inc : (List.finRange n).map some ⊆ (List.finRange m).map g := by
      intro x q
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp q
      obtain ⟨w,t⟩ := z i
      exact List.mem_map.mpr ⟨w,List.mem_finRange _,t⟩
    have nd : ((List.finRange n).map some).Nodup := by
      simp only [List.Nodup,List.pairwise_map,ne_eq,Option.some.injEq]
      exact List.nodup_finRange n
    simpa using nd.length_le_of_subset inc
  intro l i u b
  cases i with
  | some j =>
    obtain ⟨v,r,e⟩ := b.1
    rw [identity (p := fan n) rfl] at e
    exact (b.2.2 ⟨add (some j) v,.more r trivial,by rw [identity (p := fan n) rfl,e]⟩).elim
  | none =>
    refine ⟨fun w => if h : w.val < n then some (some ⟨w.val,h⟩) else none,?_⟩
    intro v r t
    obtain ⟨j,x⟩ := fanPast r t
    refine ⟨⟨j.val,Nat.lt_of_lt_of_le j.isLt l⟩,some j,by simp,?_,x⟩
    intro h
    have z := h.resolve_left (by simp)
    obtain ⟨s,p,k⟩ := b.1
    rw [identity (p := fan n) rfl] at k
    exact b.2.2 ⟨add none s,.more p ⟨j,k.symm ▸ z⟩,by rw [identity (p := fan n) rfl,k]⟩

def options (n) : Cover (Option (Fin n)) :=
  ⟨none :: (List.finRange n).map some,by intro i; cases i <;> simp⟩

theorem separation (n : Nat) :
    (∀ m, Width (fan n).Public (Fin m) ↔ n ≤ m) ∧
    ∃ (d : Law (Relay.Node (Option (Fin n))) (List (Option (Fin n))) Bool)
      (name : Relay.Node (Option (Fin n)) → Option (Option (Fin n))),
      Owners name ∧ (expose d name).Public = (fan n).Public := by
  refine ⟨fun _ => fanWidth,Relay.law (options n) (fan n).Public,
    Sum.elim some (fun _ => none),?_,Relay.binary _ _⟩
  intro i j p
  cases i <;> cases j <;> simp <;> grind

end Koto.Pennon
