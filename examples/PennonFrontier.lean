import PennonGap

namespace Koto.Pennon
open Skiff
variable {E P : Type} {a : Plant E P} {n : Nat}

/-- Every attainable cut meeting s must hit an outside name on the list. -/
def Barrier (f : Family P) (s : Mark P) (l : List P) :=
  ∀ v, f v → ∀ i, s i → v i → ∃ j ∈ l, ¬s j ∧ v j

theorem barrier {u : Mark P} {i} (h : Width a.Public (Fin n))
    (b : Block a.Public i u) :
    ∃ l : List P, l.length ≤ n ∧ (∀ j ∈ l, ¬u j) ∧
      Barrier a.Public (fun j => j = i) l := by
  classical
  obtain ⟨r,t⟩ := h i u b
  let l := (List.ofFn r).filterMap id
  let z := l.filter fun j => decide (¬u j)
  have len : l.length ≤ n := by
    simpa using List.length_filterMap_le id (List.ofFn r)
  refine ⟨z,Nat.le_trans (List.length_filter_le _ _) len,
    fun _ d => of_decide_eq_true (List.mem_filter.mp d).2,?_⟩
  rintro v g _ rfl w
  obtain ⟨k,j,e,o,y⟩ := t v g w
  have m : j ∈ l := List.mem_filterMap.mpr ⟨r k,List.mem_ofFn.mpr ⟨k,rfl⟩,e⟩
  exact ⟨j,List.mem_filter.mpr ⟨m,decide_eq_true (fun q => o (Or.inr q))⟩,
    fun q => o (Or.inl q),y⟩

/-- An apparent circular justification vanishes by considering the
first installation in the enlarged set. -/
theorem replace [DecidableEq P] {s : Mark P} {x : P} {l r : List P}
    (b : Barrier a.Public s l) (d : Barrier a.Public (fun j => j = x) r) :
    Barrier a.Public (add x s) (l.erase x ++ r) := by
  intro v g
  apply g.induct
  · exact fun _ _ h => h.elim
  intro u i _ _ q ih j t m
  by_cases prior : ∃ z, add x s z ∧ u z
  · obtain ⟨z,h,y⟩ := prior
    obtain ⟨k,k1,k2,k3⟩ := ih z h y
    exact ⟨k,k1,k2,Or.inr k3⟩
  have e : j = i := m.resolve_right fun w => prior ⟨_,t,w⟩
  subst i
  have before {k} (z : add j u k) (ne : k ≠ j) : ¬add x s k :=
    fun h => prior ⟨k,h,z.resolve_left ne⟩
  rcases t with rfl|p
  · obtain ⟨k,k1,k2,k3⟩ := d _ q _ rfl m
    exact ⟨_,List.mem_append_right _ k1,before k3 k2,k3⟩
  obtain ⟨k,k1,k2,k3⟩ := b _ q _ p m
  have away := before k3 (fun e => k2 (e.symm ▸ p))
  have ne : k ≠ x := fun r => away (Or.inl r)
  exact ⟨_,List.mem_append_left _ ((List.mem_erase_of_ne ne).mpr k1),away,k3⟩

/-- Eliminating a hidden blocker replaces one slot by at most n+1.
Each private name can be expanded once, even with cycles or sharing. -/
theorem expand {u s : Mark P} {l : List P} (hidden : Mark P)
    (width : Width a.Public (Fin (n+1)))
    (blocked : ∀ i, hidden i → ¬u i → Block a.Public i u)
    (out : ∀ i ∈ l, ¬u i) (b : Barrier a.Public s l) (fuel : Nat)
    (budget : ∃ xs : List P, xs.length ≤ fuel ∧ ∀ i, hidden i → ¬s i → i ∈ xs) :
    ∃ ys : List P, ys.length ≤ l.length + n * fuel ∧ (∀ j ∈ ys, ¬u j) ∧
      ∀ v, a.Public v → ∀ i, s i → v i → ∃ j ∈ ys, ¬s j ∧ ¬hidden j ∧ v j := by
  classical
  induction fuel using Nat.strongRecOn generalizing s l with
  | ind fuel ih =>
    by_cases hit : ∃ i ∈ l, hidden i ∧ ¬s i
    · obtain ⟨x,m,h,z⟩ := hit
      obtain ⟨xs,len,c⟩ := budget
      have mem := c x h z
      obtain ⟨r,size,e,d⟩ := barrier width (blocked x h (out x m))
      have pos : 0 < xs.length := List.length_pos_of_mem mem
      have rem : ∃ ys : List P, ys.length ≤ fuel-1 ∧ ∀ i, hidden i → ¬add x s i → i ∈ ys := by
        refine ⟨xs.erase x,by rw [List.length_erase_of_mem mem]; omega,?_⟩
        exact fun i hi no => (List.mem_erase_of_ne (fun q => no (Or.inl q))).mpr
          (c i hi (fun p => no (Or.inr p)))
      have less : ∀ i ∈ l.erase x ++ r, ¬u i :=
        fun i k => (List.mem_append.mp k).elim (fun w => out i (List.mem_of_mem_erase w)) (e i)
      obtain ⟨ys,k,t,g⟩ := ih (fuel-1) (by omega) less (replace b d) rem
      refine ⟨ys,?_,t,?_⟩
      · have p := List.length_pos_of_mem m
        rw [List.length_append,List.length_erase_of_mem m] at k
        have ar : n*fuel = n*(fuel-1)+n := by
          conv => lhs; rhs; rw [show fuel = fuel-1+1 by omega]
          rw [Nat.mul_add,Nat.mul_one]
        omega
      intro v q i h y
      obtain ⟨j,p,r,t,w⟩ := g v q i (Or.inr h) y
      exact ⟨j,p,fun u => r (Or.inr u),t,w⟩
    refine ⟨l,Nat.le_add_right _ _,out,?_⟩
    intro v q i h y
    obtain ⟨j,m,d,t⟩ := b v q i h y
    exact ⟨j,m,d,fun z => hit ⟨j,m,z,d⟩,t⟩

end Koto.Pennon
