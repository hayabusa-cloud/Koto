import Std

/-! A worker reports a field end once. The surviving owner knows its current
cursor and an interval of possible distances to the end. -/

namespace Koto.CursorReceipt

/-- At each cursor the possible distances are `lo, …, lo + n − 1`. The
    encoder sees only the absolute end. It can run before the cut is chosen. -/
def Recovers (lo n : Nat) (send : Nat → α) (read : Nat → α → Nat) : Prop :=
  ∀ (cursor : Nat) (i : Fin n), read cursor (send (cursor + lo + i.val)) = lo + i.val

def distance (lo n cursor word : Nat) : Nat :=
  lo + (word + (n - (cursor + lo) % n)) % n

theorem distance_exact (lo n : Nat) : Recovers lo n (· % n) (distance lo n) := by
  intro cursor i
  unfold distance
  congr 1
  let base := cursor + lo
  change ((base + i.val) % n + (n - base % n)) % n = i.val
  rw [Nat.mod_add_mod, Nat.add_assoc, ← Nat.mod_add_mod base n (i.val + (n - base % n))]
  have inRange := Nat.mod_lt base (Nat.zero_lt_of_lt i.isLt)
  rw [show base % n + (i.val + (n - base % n)) = i.val + n by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]

private theorem distinct {lo n : Nat} {send : Nat → α} {read : Nat → α → Nat}
    (ok : Recovers lo n send read) (cursor : Nat) {i j : Fin n}
    (eq : send (cursor + lo + i.val) = send (cursor + lo + j.val)) : i = j := by
  exact Fin.ext (Nat.add_left_cancel (((ok cursor i).symm.trans (congrArg (read cursor) eq)).trans (ok cursor j)))

private theorem block_nodup {lo n : Nat} {send : Nat → α} {read : Nat → α → Nat}
    (ok : Recovers lo n send read) (cursor : Nat) :
    ((List.finRange n).map fun i => send (cursor + lo + i.val)).Nodup :=
  (List.nodup_finRange n).map (S := fun a b : α => a ≠ b) (f := fun i : Fin n => send (cursor + lo + i.val))
    (fun _ _ ne eq => ne (distinct ok cursor eq))

/-- An interval of n possible distances requires exactly n report values. -/
theorem messages (lo n m : Nat) (positive : 0 < n) :
    (∃ (send : Nat → Fin m) (read : Nat → Fin m → Nat), Recovers lo n send read) ↔ n ≤ m := by
  constructor
  · rintro ⟨send, read, ok⟩
    have sub : (List.finRange n).map (fun i => send (0 + lo + i.val)) ⊆ List.finRange m :=
      fun a _ => List.mem_finRange a
    simpa using (block_nodup ok 0).length_le_of_subset sub
  · intro fits
    exact ⟨fun e => ⟨e % n, Nat.lt_of_lt_of_le (Nat.mod_lt e positive) fits⟩,
      fun c word => distance lo n c word.val, distance_exact lo n⟩

/-- Overlapping cursor intervals force an optimal encoder to repeat exactly
    the word that just left the interval. -/
theorem periodic {lo n : Nat} (positive : 0 < n) {send : Nat → Fin n} {read : Nat → Fin n → Nat}
    (ok : Recovers lo n send read) (c : Nat) : send (c + lo + n) = send (c + lo) := by
  let block := (List.finRange n).map fun i => send (c + lo + i.val)
  have present : send (c + lo + n) ∈ block := by
    by_cases h : send (c + lo + n) ∈ block
    · exact h
    · have nd : (send (c + lo + n) :: block).Nodup := List.nodup_cons.mpr ⟨h, block_nodup ok c⟩
      have sub : send (c + lo + n) :: block ⊆ List.finRange n := fun a _ => List.mem_finRange a
      have bad := nd.length_le_of_subset sub
      simp [block] at bad
      omega
  obtain ⟨i, _, same⟩ := List.mem_map.mp present
  by_cases first : i.val = 0
  · simpa [first] using same.symm
  · let left : Fin n := ⟨i.val - 1, by have := i.isLt; omega⟩
    let right : Fin n := ⟨n - 1, by omega⟩
    have same' : send (c+1 + lo + left.val) = send (c+1 + lo + right.val) := by
      simpa only [left, right, show c+1+lo+(i.val-1) = c+lo+i.val by omega,
        show c+1+lo+(n-1) = c+lo+n by omega] using same
    have impossible := congrArg Fin.val (distinct ok (c+1) same')
    change i.val - 1 = n - 1 at impossible
    have := i.isLt
    omega

/-- On the eligible ends every optimum is a relabeling of the first n
    messages. Those messages are pairwise distinct by recovery at cursor zero. -/
theorem canonical {lo n : Nat} (positive : 0 < n) {send : Nat → Fin n} {read : Nat → Fin n → Nat}
    (ok : Recovers lo n send read) (k : Nat) : send (lo + k) = send (lo + k % n) := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases small : k < n
    · rw [Nat.mod_eq_of_lt small]
    · have fits : n ≤ k := by omega
      have repeatAt := periodic positive ok (k - n)
      rw [show k-n+lo+n = lo+k by omega, Nat.add_comm (k-n) lo] at repeatAt
      rw [repeatAt, Nat.mod_eq_sub_mod fits]
      exact ih (k-n) (by omega)

/-- Even an unlimited end report cannot distinguish two cuts of the same
    field if the successor loses all information about the cursor. -/
theorem cursor_needed {lo n : Nat} (wide : 2 ≤ n) (send : Nat → α) (read : α → Nat) :
    ¬ Recovers lo n send (fun _ => read) := by
  intro ok
  have a := ok 0 ⟨1, by omega⟩
  have b := ok 1 ⟨0, by omega⟩
  simp only [Nat.zero_add, Nat.add_zero, Nat.add_comm 1 lo] at a b
  omega

/-- For any owner observation, an optimal end-only code exists precisely
    when that observation determines the cursor modulo the interval size. -/
theorem optimal_view (lo n : Nat) (np : 0 < n) (view : Nat → β) :
    (∃ (send : Nat → Fin n) (read : β → Fin n → Nat),
      Recovers lo n send (fun c => read (view c))) ↔
      ∀ c d, view c = view d → c % n = d % n := by
  constructor
  · rintro ⟨send, read, ok⟩ c d same
    let i : Fin n := ⟨((n - c%n) + d%n) % n, Nat.mod_lt _ np⟩
    have align : (c+i.val)%n = d%n := by
      change (c+(((n-c%n)+d%n)%n))%n = d%n
      rw [Nat.add_mod_mod, ← Nat.mod_add_mod c n, ← Nat.add_assoc,
        Nat.add_sub_of_le (Nat.le_of_lt (Nat.mod_lt c np)), Nat.add_mod_left, Nat.mod_mod]
    have eq : send (c+lo+i.val) = send (d+lo) := by
      rw [show c+lo+i.val = lo+(c+i.val) by omega, Nat.add_comm d lo,
        canonical np ok (c+i.val), align, ← canonical np ok d]
    have a := ok c i
    have b := ok d ⟨0,np⟩
    simp only [Nat.add_zero] at b
    change read (view c) _ = _ at a
    rw [same, eq, b] at a
    have zero : i.val = 0 := by omega
    simpa only [zero, Nat.add_zero] using align
  · intro sufficient
    classical
    let cursor (b : β) := if h : ∃ c, view c = b then Classical.choose h else 0
    have phase (c) : cursor (view c) % n = c % n := by
      have existsAt : ∃ d, view d = view c := ⟨c,rfl⟩
      simp only [cursor, dite_eq_left existsAt]
      exact sufficient _ _ (Classical.choose_spec existsAt)
    refine ⟨fun e => ⟨e%n, Nat.mod_lt _ np⟩, fun b w => distance lo n (cursor b) w.val, ?_⟩
    intro c i
    have base : (cursor (view c)+lo)%n = (c+lo)%n := by
      rw [← Nat.mod_add_mod (cursor (view c)) n, phase, Nat.mod_add_mod]
    simpa only [distance, base] using ((distance_exact lo n c i) :
      distance lo n c ((c+lo+i.val)%n) = lo+i.val)

end Koto.CursorReceipt
