import TernPattern
import BraidGraph

namespace Koto.Tern
open Braid
variable {E V K X : Type}

def kernel (u : E → V) : Scope E :=
  ⟨fun i j => u i = u j,⟨fun _ => rfl,Eq.symm,Eq.trans⟩⟩

def collision (r : Scope E) := ∃ i j, i ≠ j ∧ r.tie i j

theorem arity (d : Cover E) :
    Realizes V (@collision E) ↔ ∃ u : E → V, Function.Injective u := by
  rw [classification]
  constructor
  · intro h
    obtain ⟨u,l,_,t⟩ := h (kernel (@id E)) (fun ⟨_,_,e,v⟩ => e v)
    refine ⟨u,fun {i j} e => ?_⟩
    exact Classical.byContradiction fun n =>
      t (kernel u) (fun _ _ _ _ g => g) ⟨i,j,n,e⟩
  rintro ⟨u,h⟩ r n
  refine ⟨u,d.items,fun i j e =>
    congrArg u (Classical.byContradiction (fun z => n ⟨i,j,z,e⟩)),?_⟩
  rintro q g ⟨i,j,v,t⟩
  exact v (h (g i (d.full i) j (d.full j) t))

theorem size {n k : Nat} (u : Fin n → Fin k) (h : Function.Injective u) : n ≤ k := by
  have d : ((List.finRange n).map u).Nodup :=
    (List.nodup_finRange n).map u (fun _ _ g e => g (h e))
  have l := d.length_le_of_subset (l₂ := List.finRange k) (fun i _ => List.mem_finRange i)
  simpa using l

theorem hierarchy (n : Nat) :
    Realizes (Fin (n+1)) (@collision (Fin (n+1))) ∧
    ¬ Realizes (Fin n) (@collision (Fin (n+1))) := by
  rw [arity (indices _),arity (indices _)]
  refine ⟨⟨id,fun _ _ h => h⟩,?_⟩
  rintro ⟨u,h⟩
  exact Nat.not_succ_le_self n (size u h)

/-- One family passes all tests mixing at most n distinct versions,
but admits a bad execution mixing n+1. The environment observes only bits. -/
theorem properTests (n : Nat) :
    ∃ (K X : Type) (m : Machine (Fin (n+1)) K X) (c : Fin (n+1) → K → Bool),
      (∀ (w : Fin n → Fin (n+1)) (u : Fin (n+1) → Fin n), m.Safe (fun i => c (w (u i)))) ∧
      ∃ v : Fin (n+1) → Fin (n+1), ¬m.Safe (fun i => c (v i)) := by
  obtain ⟨K,X,m,c,h⟩ := (hierarchy n).1
  refine ⟨K,X,m,c,?_,?_⟩
  · intro w u
    have t : collision (kernel u) := by
      apply Classical.byContradiction
      intro z
      exact Nat.not_succ_le_self n (size u (fun {i j} e =>
        Classical.byContradiction (fun d => z ⟨i,j,d,e⟩)))
    exact (h _).mpr t (fun i => w (u i)) (fun _ _ e => congrArg w e)
  apply Classical.byContradiction
  intro z
  have t := (h (kernel id)).mp (fun v _ => Classical.byContradiction (fun e => z ⟨v,e⟩))
  obtain ⟨_,_,a,e⟩ := t
  exact a e

end Koto.Tern
