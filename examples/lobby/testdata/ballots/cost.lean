import Placements

/-! Import the certificate emitted by `koto link -placements -emit-lean` for this room. -/

namespace Koto.BallotCost
open Link Link.Buffered Link.Buffered.Placement PlacementCertificate

abbrev Desk := Fin 8
def edge (i : Desk) : Route := (i.val, (i.val + 1) % 8)
def total (b : Capacity) : Nat := ((List.finRange 8).map (fun i => b (edge i))).sum

private theorem sumMono (is : List Desk) {a b : Capacity} (le : Below a b) :
    (is.map (fun i => a (edge i))).sum ≤ (is.map (fun i => b (edge i))).sum := by
  induction is with
  | nil => exact Nat.le_refl _
  | cons i rest ih => exact Nat.add_le_add (le (edge i)) ih

private def slotClauses : List Plan :=
  ((List.finRange 8).map fun i => [⟨edge i, 1⟩]) ++
    [(List.finRange 8).map fun i => ⟨edge i, 5⟩]

/-- A room can deliver every ballot and return its eight results exactly when
    each ring route can hold one ballot and at least one route can hold five. -/
theorem feasible (b : Capacity) :
    CanReturn b start ↔ (∀ i : Desk, 1 ≤ b (edge i)) ∧ ∃ i : Desk, 5 ≤ b (edge i) := by
  rw [byRequirements]
  have same : requirements.Perm slotClauses := by decide
  have sat : Satisfies b requirements ↔ Satisfies b slotClauses :=
    ⟨fun h c m => h c (same.mem_iff.mpr m), fun h c m => h c (same.mem_iff.mp m)⟩
  rw [sat]
  let major : Plan := (List.finRange 8).map fun i => ⟨edge i, 5⟩
  have large : Hits b major ↔ ∃ i : Desk, 5 ≤ b (edge i) := by
    constructor
    · rintro ⟨d, mem, enough⟩
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp mem
      exact ⟨i, enough⟩
    · rintro ⟨i, enough⟩
      exact ⟨_, List.mem_map.mpr ⟨i, List.mem_finRange _, rfl⟩, enough⟩
  simp only [Satisfies, slotClauses, List.forall_mem_append, List.forall_mem_map,
    List.forall_mem_cons]
  simpa [Hits, major] using (and_congr_right (a := ∀ i : Desk, 1 ≤ b (edge i)) (fun _ => large))

/-- Count only slots on the eight directed routes. Every minimal placement
    costs twelve and every budget of twelve or more admits a complete room. -/
theorem budget (limit : Nat) :
    (∃ b, CanReturn b start ∧ total b ≤ limit) ↔ 12 ≤ limit := by
  rw [affordable total (fun _ _ le => sumMono _ le)]
  have cost : ∀ p ∈ allocations, total (assigned p) = 12 := by decide
  constructor
  · rintro ⟨p, mem, bound⟩
    rwa [cost p mem] at bound
  · intro enough
    have mem : allocation0 ∈ allocations := by decide
    exact ⟨allocation0, mem, (cost allocation0 mem) ▸ enough⟩

#print axioms feasible
#print axioms budget
end Koto.BallotCost
