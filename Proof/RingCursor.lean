import Proof.CursorReceipt

/-! Recovery when the surviving stream owner exposes only its position in a ring. -/

namespace Koto.CursorReceipt.Ring

/-- The sender sees the absolute field end, including the lap. The receiver
    sees only the slot of its acknowledged byte and the sender's word. -/
def Admits (slots lo n words : Nat) : Prop :=
  ∃ (send : Nat → Fin words) (read : Nat → Fin words → Nat),
    Recovers lo n send (fun c => read (c % slots))

/-- A single end has two different meanings at the same slot. -/
theorem slots_needed {q lo n m : Nat} (pos : 0 < q) (ok : Admits q lo n m) : n ≤ q := by
  apply Nat.le_of_not_gt
  intro h
  obtain ⟨send, read, recovers⟩ := ok
  have a := recovers 0 ⟨q, by omega⟩
  have b := recovers q ⟨0, by omega⟩
  simp only [Nat.zero_mod, Nat.mod_self, Nat.zero_add, Nat.add_zero, Nat.add_comm q lo] at a b
  omega

private theorem fin_bound (f : Fin a → Fin b) (inj : ∀ i j, f i = f j → i = j) : a ≤ b := by
  have nd : ((List.finRange a).map f).Nodup := (List.nodup_finRange a).map (S := fun x y : Fin b => x ≠ y) (f := f)
    (fun x y ne eq => ne (inj x y eq))
  simpa using nd.length_le_of_subset (l₂ := List.finRange b) (fun i _ => List.mem_finRange i)

/-- Each end with a common word reserves n different receiver slots.
    Count those slots even when the encoder varies its words across laps. -/
private theorem packing {q n m : Nat} (np : 0 < n) (wide : n ≤ q) (mark : Fin q → Fin m)
    (slot : Fin q → Fin n → Fin q)
    (unique : ∀ e f i j, mark e = mark f → slot e i = slot f j → e = f ∧ i = j) :
    q ≤ m * (q / n) := by
  let rows (w : Fin m) := (List.finRange q).filter fun e => mark e == w
  have member (e : Fin q) : e ∈ rows (mark e) := by simp [rows, List.mem_finRange]
  have bounded (w : Fin m) : (rows w).length ≤ q / n := by
    apply (Nat.le_div_iff_mul_le np).2
    let row (k : Fin ((rows w).length * n)) := (rows w)[k.val / n]'((Nat.div_lt_iff_lt_mul np).2 k.isLt)
    let col (k : Fin ((rows w).length * n)) : Fin n := ⟨k.val % n, Nat.mod_lt _ np⟩
    have label (k) : mark (row k) = w := by
      have mem : row k ∈ rows w := List.getElem_mem _
      exact beq_iff_eq.mp (List.mem_filter.mp mem).2
    apply fin_bound (fun k => slot (row k) (col k))
    intro i j eq
    obtain ⟨hr, hc⟩ := unique _ _ _ _ ((label i).trans (label j).symm) eq
    have nd : (rows w).Nodup := (List.nodup_finRange q).filter _
    have sameRow : i.val / n = j.val / n := nd.getElem_inj.mp hr
    have sameCol : i.val % n = j.val % n := congrArg Fin.val hc
    apply Fin.ext
    rw [← Nat.div_add_mod i.val n, sameRow, sameCol, Nat.div_add_mod]
  let width := q / n
  have wp : 0 < width := Nat.div_pos wide np
  let rank (e : Fin q) := (rows (mark e)).idxOf e
  have fits (e) : rank e < width := Nat.lt_of_lt_of_le (List.idxOf_lt_length_of_mem (member e)) (bounded _)
  let addr (e : Fin q) : Fin (m * width) := ⟨width * (mark e).val + rank e, by
    calc
      _ < width * ((mark e).val + 1) := by rw [Nat.mul_succ]; exact Nat.add_lt_add_left (fits e) _
      _ ≤ m * width := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ (mark e).isLt⟩
  apply fin_bound addr
  intro e f eq
  have same := congrArg Fin.val eq
  change width * (mark e).val + rank e = width * (mark f).val + rank f at same
  have labels := congrArg (· / width) same
  simp only [Nat.mul_add_div wp, Nat.div_eq_of_lt (fits _), Nat.add_zero] at labels
  have words : mark e = mark f := Fin.ext labels
  have ranks := congrArg (· % width) same
  simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt (fits _)] at ranks
  change (rows (mark e)).idxOf e = (rows (mark f)).idxOf f at ranks
  rw [words] at ranks
  have inside := member e
  rw [words] at inside
  have he := List.getElem_idxOf (List.idxOf_lt_length_of_mem inside)
  have hf := List.getElem_idxOf (List.idxOf_lt_length_of_mem (member f))
  have equality := congrArg (fun k => (rows (mark f))[k]?) ranks
  simpa only [List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem inside),
    List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem (member f)), he, hf, Option.some.injEq] using equality

private theorem words_needed {q lo n m : Nat} (np : 0 < n) (qp : 0 < q)
    (ok : Admits q lo n m) : q ≤ m * (q / n) := by
  have wide := slots_needed qp ok
  obtain ⟨send, read, recovers⟩ := ok
  let mark (e : Fin q) := send (q + e.val + lo)
  let slot (e : Fin q) (i : Fin n) : Fin q := ⟨(q + e.val - i.val) % q, Nat.mod_lt _ qp⟩
  have seen (e : Fin q) (i : Fin n) : read (slot e i).val (mark e) = lo + i.val := by
    have h := recovers (q + e.val - i.val) i
    have := i.isLt
    simpa only [slot, mark, show q+e.val-i.val+lo+i.val = q+e.val+lo by omega] using h
  have restore (e : Fin q) (i : Fin n) : ((slot e i).val + i.val) % q = e.val := by
    change ((q + e.val - i.val) % q + i.val) % q = e.val
    have := i.isLt
    rw [Nat.mod_add_mod, Nat.sub_add_cancel (by omega), Nat.add_mod_left, Nat.mod_eq_of_lt e.isLt]
  apply packing np wide mark slot
  intro e f i j word pos
  have same := seen e i
  rw [word, pos, seen f j] at same
  have ij : i = j := Fin.ext (Nat.add_left_cancel same.symm)
  subst j
  exact ⟨Fin.ext ((restore e i).symm.trans (by rw [pos, restore])), rfl⟩

/-- Group consecutive products into bins of width q/n. -/
def encode (q n last : Nat) : Nat := ((q / n) * last % q) / (q / n)

/-- The last position of a bin is less than one stride beyond its true
    endpoint. Divide its forward distance from the owner by that stride. -/
def decode (q lo n slot word : Nat) : Nat :=
  let stride := q / n
  let base := (stride * (slot + lo)) % q
  let last := (word + 1) * stride - 1
  lo + distance 0 q base (last % q) / stride

/-- Both directions use a fixed number of arithmetic operations. The
    decoder uses no search, lookup table or access to the field bytes. -/
theorem code_exact {q n : Nat} (np : 0 < n) (wide : n ≤ q) (lo : Nat) :
    Recovers lo n (encode q n) (fun c => decode q lo n (c % q)) := by
  intro c i
  let a := q / n
  let start := a * (c + lo)
  let y := (a * (c + lo + i.val)) % q
  let pad := (a - 1) - y % a
  have ap : 0 < a := Nat.div_pos wide np
  have short : pad < a := by dsimp [pad]; omega
  have enough : a * n ≤ q := (Nat.le_div_iff_mul_le np).1 (Nat.le_refl _)
  have room := Nat.mul_le_mul_left a (Nat.succ_le_of_lt i.isLt)
  rw [Nat.mul_succ] at room
  have fits : a*i.val + pad < q := by omega
  have base : (a * (c%q + lo)) % q = start % q := by
    rw [← Nat.mul_mod_mod a (c%q+lo) q, Nat.mod_add_mod, Nat.mul_mod_mod]
  have last : (y/a+1)*a - 1 = y+pad := by
    rw [Nat.add_one_mul, Nat.mul_comm (y/a) a]
    have := Nat.div_add_mod y a
    have := Nat.mod_lt y ap
    dsimp [pad]; omega
  have target : (y+pad)%q = (start%q+(a*i.val+pad))%q := by
    unfold y start
    rw [Nat.mod_add_mod, Nat.mod_add_mod, Nat.mul_add, Nat.add_assoc]
  have delta := distance_exact 0 q (start % q) ⟨a*i.val+pad, fits⟩
  simp only [Nat.add_zero, Nat.zero_add] at delta
  change lo + distance 0 q (a*(c%q+lo)%q) (((y/a+1)*a-1)%q) / a = lo + i.val
  rw [base, last, target, delta, Nat.mul_add_div ap, Nat.div_eq_of_lt short, Nat.add_zero]

/-- A code exists exactly when all candidate distances fit in one lap and the words
    can accommodate all slots at q/n ends per word. Division rounds down. -/
theorem messages (q lo n m : Nat) (qp : 0 < q) (np : 0 < n) :
    Admits q lo n m ↔ n ≤ q ∧ q ≤ m * (q / n) := by
  constructor
  · intro ok; exact ⟨slots_needed qp ok, words_needed np qp ok⟩
  · rintro ⟨wide, capacity⟩
    have fits (last : Nat) : encode q n last < m :=
      (Nat.div_lt_iff_lt_mul (Nat.div_pos wide np)).2 (Nat.lt_of_lt_of_le (Nat.mod_lt _ qp) capacity)
    exact ⟨fun e => ⟨_, fits e⟩, fun c w => decode q lo n c w.val, code_exact np wide lo⟩

/-- Keeping the optimal n-word receipt works on a ring exactly when its
    capacity is a multiple of the interval size. -/
theorem optimal_slots (q lo n : Nat) (qp : 0 < q) (np : 0 < n) :
    Admits q lo n n ↔ n ∣ q := by
  rw [messages _ _ _ _ qp np]
  constructor
  · rintro ⟨_, cap⟩
    exact ⟨q/n, Nat.le_antisymm cap (Nat.mul_div_le q n)⟩
  · rintro ⟨k, rfl⟩
    have kp : 0 < k := by cases k <;> simp_all
    refine ⟨?_, ?_⟩
    · simpa only [Nat.mul_one] using Nat.mul_le_mul_left n kp
    · simp only [Nat.mul_div_cancel_left _ np, Nat.le_refl]

private theorem dvd_sub_of_phase {x y d : Nat} (eq : x % d = y % d) : d ∣ x - y := by
  rw [← Nat.div_add_mod x d, ← Nat.div_add_mod y d, eq, Nat.add_sub_add_right, ← Nat.mul_sub]
  exact Nat.dvd_mul_right _ _

/-- If the end receipt stays optimal, how much additional evidence must
    the owner keep beside its ring slot? One lap advances the phase by q.
    Exactly n / gcd(q,n) laps produce distinguishable phases at slot zero. -/
theorem auxiliary_messages (q lo n m : Nat) (qp : 0 < q) (np : 0 < n) :
    (∃ (extra : Nat → Fin m) (send : Nat → Fin n) (read : Nat × Fin m → Fin n → Nat),
      Recovers lo n send (fun c => read (c%q, extra c))) ↔ n / Nat.gcd q n ≤ m := by
  let laps := Nat.lcm q n / q
  have count : laps = n / Nat.gcd q n := by
    dsimp [laps]; rw [Nat.lcm_eq_mul_div, Nat.mul_div_assoc _ (Nat.gcd_dvd_right _ _),
      Nat.mul_div_cancel_left _ qp]
  have period : q*laps = Nat.lcm q n := Nat.mul_div_cancel' (Nat.dvd_lcm_left q n)
  have lp : 0 < laps := Nat.div_pos (Nat.le_lcm_left q np) qp
  rw [← count]
  constructor
  · rintro ⟨extra, send, read, ok⟩
    have phases := (optimal_view lo n np (fun c => (c%q, extra c))).1 ⟨send, read, ok⟩
    have separates (i j : Fin laps) (order : i.val < j.val) :
        (q*j.val)%n ≠ (q*i.val)%n := by
      intro eq
      have div := dvd_sub_of_phase eq
      rw [← Nat.mul_sub] at div
      have multiple := Nat.lcm_dvd (Nat.dvd_mul_right q (j.val-i.val)) div
      have pos := Nat.mul_pos qp (show 0 < j.val-i.val by omega)
      have minPeriod := Nat.le_of_dvd pos multiple
      have before := Nat.mul_lt_mul_of_pos_left
        (show j.val-i.val < laps by have := j.isLt; omega) qp
      omega
    apply fin_bound (fun i => extra (q*i.val))
    intro i j eq
    have same := phases (q*i.val) (q*j.val) (by simp [eq])
    by_cases lt : i.val < j.val
    · exact absurd same.symm (separates i j lt)
    by_cases gt : j.val < i.val
    · exact absurd same (separates j i gt)
    exact Fin.ext (by omega)
  · intro capacity
    let extra (c : Nat) : Fin m := ⟨(c/q)%laps, Nat.lt_of_lt_of_le (Nat.mod_lt _ lp) capacity⟩
    refine ⟨extra, (optimal_view lo n np (fun c => (c%q, extra c))).2 ?_⟩
    intro c d same
    have slot : c%q = d%q := congrArg Prod.fst same
    have lap : (c/q)%laps = (d/q)%laps := congrArg (fun x => x.2.val) same
    have joint : c % Nat.lcm q n = d % Nat.lcm q n := by
      rw [← period, Nat.mod_mul, Nat.mod_mul, slot, lap]
    simpa only [Nat.mod_mod_of_dvd _ (Nat.dvd_lcm_right q n)] using congrArg (· % n) joint

end Koto.CursorReceipt.Ring
