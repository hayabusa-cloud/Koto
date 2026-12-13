import Std

/-! A lower certificate names the report to try at each pending
    partition. The checker reconstructs all branches, including the
    possibility of a fresh label. The search order is immaterial. -/
namespace Koto.ReplyBound

abbrev Partition := List (List Nat)

def reuse (can : Nat → Nat → Bool) (x : Nat) : Partition → List Partition
  | [] => []
  | bucket :: rest =>
    let here := if bucket.all (can x) then [(x :: bucket) :: rest] else []
    here ++ (reuse can x rest).map (bucket :: ·)

/-- Try existing classes newest first, then one fresh class. -/
def probe (can : Nat → Nat → Bool) (n : Nat) (pending : List Partition) (x : Nat) :=
  match pending with
  | [] => []
  | p :: ps =>
    let fresh := if p.length + 1 < n then [[x] :: p] else []
    reuse can x p ++ fresh ++ ps

def check (can : Nat → Nat → Bool) (n : Nat) (trace : List Nat) :=
  (trace.foldl (probe can n) [[]]).isEmpty

variable {α : Type} {f : Nat → α} {can : Nat → Nat → Bool} {x n : Nat}
  {p : Partition} {ps : List Partition} {xs : List Nat}

private inductive Fits (f : Nat → α) : Partition → List Nat → Prop
  | nil : Fits f [] []
  | cons {g gs i is} (same : ∀ y ∈ g, f y = f i) (tail : Fits f gs is) :
      Fits f (g :: gs) (i :: is)

private theorem Fits.length (h : Fits f p xs) : p.length = xs.length := by
  induction h <;> simp_all

private theorem place (law : ∀ x y, f x = f y → can x y = true)
    (h : Fits f p xs) (used : f x ∈ xs.map f) :
    ∃ q ∈ reuse can x p, Fits f q xs := by
  induction h with
  | nil => simp at used
  | @cons g gs i is same tail ih =>
    rw [List.map_cons,List.mem_cons] at used
    rw [reuse]
    rcases used with eq | later
    · have yes : g.all (can x) = true :=
        List.all_eq_true.mpr fun y hy => law _ _ (eq.trans (same y hy).symm)
      refine ⟨(x :: g) :: gs,by simp [yes],.cons ?_ tail⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | inTail
      · exact eq
      exact same _ inTail
    obtain ⟨q,hq,hfit⟩ := ih later
    exact ⟨g :: q,List.mem_append_right _ (List.mem_map.mpr ⟨q,hq,rfl⟩),.cons same hfit⟩

private def Possible (f : Nat → α) (ps : List Partition) :=
  ∃ p ∈ ps, ∃ xs, (xs.map f).Nodup ∧ Fits f p xs

private theorem keep (law : ∀ x y, f x = f y → can x y = true)
    (few : ∀ xs : List Nat, (xs.map f).Nodup → xs.length < n)
    (h : Possible f ps) : Possible f (probe can n ps x) := by
  obtain ⟨p,hp,xs,unique,fit⟩ := h
  cases ps with
  | nil => simp at hp
  | cons a ps =>
    rw [probe]
    rcases List.mem_cons.mp hp with rfl | later
    · by_cases used : f x ∈ xs.map f
      · obtain ⟨q,hq,ok⟩ := place law fit used
        exact ⟨q,List.mem_append_left _ (List.mem_append_left _ hq),xs,unique,ok⟩
      have new : ((x :: xs).map f).Nodup := List.nodup_cons.mpr ⟨used,unique⟩
      have bound := few _ new
      simp only [List.length_cons] at bound
      refine ⟨[x] :: _,List.mem_append_left _ (List.mem_append_right _ ?_),x :: xs,new,
        .cons (by simp) fit⟩
      simp [fit.length,bound]
    exact ⟨p,List.mem_append_right _ later,xs,unique,fit⟩

/-- A successful replay forces n distinct outputs on actual inputs,
    even for an arbitrary target type. -/
theorem lower {trace : List Nat} (ok : check can n trace = true)
    (law : ∀ x y, f x = f y → can x y = true) :
    ∃ xs : List Nat, n ≤ xs.length ∧ (xs.map f).Nodup := by
  apply Classical.byContradiction
  intro no
  have few (xs : List Nat) (unique : (xs.map f).Nodup) : xs.length < n :=
    Nat.lt_of_not_ge fun le => no ⟨xs,le,unique⟩
  have replay (todo : List Nat) (ps : List Partition) (start : Possible f ps) :
      Possible f (todo.foldl (probe can n) ps) := by
    induction todo generalizing ps with
    | nil => exact start
    | cons _ _ ih => exact ih _ (keep law few start)
  have done := replay trace [[]] ⟨[],by simp,[],by simp,.nil⟩
  have empty := List.isEmpty_iff.mp ok
  rw [empty] at done
  simp [Possible] at done

end Koto.ReplyBound
