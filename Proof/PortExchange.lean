import Proof.PortCut

/-! Two endpoints can have different instruction positions for the same
    exchange. Number only the edges, in the order used by transport replay.
    A local step still occupies a position, but has no exchange number. -/
namespace Koto.Port.Target

open Lifetime.Causal

def exchanges (role : Nat) : Nat → List Beat → List (Option Nat)
  | _, [] => []
  | n, .localStep i _ :: bs =>
    let tail := exchanges role n bs
    if role = i then none :: tail else tail
  | n, .exchange i j .. :: bs =>
    let tail := exchanges role (n+1) bs
    if role = i ∨ role = j then some n :: tail else tail

private theorem occurrence (role n : Nat) (x : Counts Nat) (left right : List Beat)
    {i j a b} (participates : role = i ∨ role = j) :
    (exchanges role n (left ++ .exchange i j a b :: right))[(project role left).length]? =
      some (some (n + (Cut.layout x left).edges.length)) := by
  induction left generalizing n x with
  | nil => simp [project,exchanges,participates,Cut.layout]
  | cons beat bs ih =>
    cases beat with
    | localStep k op =>
      specialize ih n (if calls op = 1 then nextCount x k else x)
      by_cases h : role = k <;> simpa [project,Beat.atRole,exchanges,h,Cut.layout] using ih
    | exchange k l c d =>
      specialize ih (n+1) (nextCount (nextCount x k) l)
      rw [Nat.add_right_comm,Nat.add_assoc] at ih
      by_cases h : role = k
      · simpa [project,Beat.atRole,exchanges,h,Cut.layout] using ih
      by_cases g : role = l
      · subst role
        simpa [project,Beat.atRole,exchanges,h,Cut.layout] using ih
      · simpa [project,Beat.atRole,exchanges,h,g,Cut.layout] using ih

/-- Both ends select the same zero-based graph edge, including transfers. -/
theorem paired (left right : List Beat) (i j : Nat) (a b : Op) :
    let plan := left ++ .exchange i j a b :: right
    let tag := (Cut.graph left).edges.length
    (exchanges i 0 plan)[(project i left).length]? = some (some tag) ∧
    (exchanges j 0 plan)[(project j left).length]? = some (some tag) := by
  constructor
  · simpa [Cut.graph] using occurrence i 0 (fun _ => 0) left right
      (i := i) (j := j) (a := a) (b := b) (.inl rfl)
  · simpa [Cut.graph] using occurrence j 0 (fun _ => 0) left right
      (i := i) (j := j) (a := a) (b := b) (.inr rfl)

theorem edge (x : Counts Nat) (left right : List Beat) (i j : Nat) (a b : Op) (ne : i ≠ j) :
    let past := Cut.layout x left
    (Cut.layout x (left ++ .exchange i j a b :: right)).edges[past.edges.length]? =
      some ⟨⟨j,past.limit j⟩,⟨i,past.limit i⟩⟩ := by
  induction left generalizing x with
  | nil => simp [Cut.layout,nextCount,Ne.symm ne]
  | cons beat bs ih =>
    cases beat with
    | localStep k op => simpa [Cut.layout] using ih (if calls op = 1 then nextCount x k else x)
    | exchange k l _ _ => simpa [Cut.layout] using ih (nextCount (nextCount x k) l)

private theorem ordered (role n : Nat) (bs : List Beat) :
    let tags := (exchanges role n bs).filterMap id
    (∀ k ∈ tags, n ≤ k) ∧ tags.Nodup := by
  induction bs generalizing n with
  | nil => simp [exchanges]
  | cons beat bs ih =>
    cases beat with
    | localStep k op =>
      by_cases h : role = k <;> simpa [exchanges,h] using ih n
    | exchange k l _ _ =>
      obtain ⟨lower,unique⟩ := ih (n+1)
      by_cases h : role = k ∨ role = l
      · simp only [exchanges,ite_eq_left h,List.filterMap_cons,id_eq,List.nodup_cons]
        exact ⟨fun v hv => (List.mem_cons.mp hv).elim (fun e => e ▸ Nat.le_refl _)
          (fun tail => Nat.le_of_succ_le (lower v tail)),
          fun bad => Nat.lt_irrefl _ (lower n bad),unique⟩
      · simp only [exchanges,ite_eq_right h]
        exact ⟨fun v hv => Nat.le_of_succ_le (lower v hv),unique⟩

/-- A repeated packet can never name a later exchange of this role. -/
theorem separate (role : Nat) (bs : List Beat) :
    ((exchanges role 0 bs).filterMap id).Nodup :=
  (ordered role 0 bs).2

end Koto.Port.Target
