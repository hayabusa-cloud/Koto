import Proof.DiscoveryPacking

/-! Cost of placing the two first encoders together or apart.
    The answer may see both reports even in the lower bound for
    separate encoders. The first encoders then have no common input. -/
namespace Koto.Discovery.Placement

variable {a b : Table} {m n : Nat}

private def cross (xs ys : List Nat) :=
  xs.flatMap fun x => ys.map (fun y => (x,y))

private theorem mem {xs ys : List Nat} {p : Nat × Nat} :
    p ∈ cross xs ys ↔ p.1 ∈ xs ∧ p.2 ∈ ys := by
  cases p
  simp [cross]

private theorem length (xs ys : List Nat) :
    (cross xs ys).length = xs.length * ys.length := by
  induction xs with
  | nil => simp [cross]
  | cons x xs ih =>
    simp only [cross,List.flatMap_cons,List.length_append,List.length_map] at *
    rw [ih,List.length_cons,Nat.succ_mul,Nat.add_comm]

private theorem distinct {xs ys : List Nat} (hx : xs.Nodup) (hy : ys.Nodup) :
    (cross xs ys).Nodup := by
  apply List.pairwise_flatMap.mpr
  constructor
  · exact fun _ _ => List.pairwise_map.mpr (hy.imp fun ne eq => ne (congrArg Prod.snd eq))
  apply hx.imp
  intro i j ne x h y k eq
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp k
  exact ne (congrArg Prod.fst eq)

private theorem arithmetic (ca : a.check = true) (cb : b.check = true) :
    a.keys * b.keys + a.isolated.length * b.isolated.length = 2 * joint a b := by
  obtain ⟨_,ka,sa⟩ := Table.counts ca
  obtain ⟨_,kb,sb⟩ := Table.counts cb
  simp only [joint,ka,kb,sa,sb,Nat.add_mul,Nat.mul_add,Nat.two_mul]
  omega

/-- Any admissible sender must distinguish keys after the bit.
    Even before the bit, two isolated inputs cannot share their
    label with another report pair. No factorization is required. -/
theorem joint_minimum (ca : a.check = true) (cb : b.check = true)
    (send : Nat × Nat → Fin n × Bool)
    (unique : ∀ x y, x.1 < a.keys → x.2 < b.keys → y.1 < a.keys → y.2 < b.keys →
      send x = send y → x = y)
    (only : ∀ x y, x.1 ∈ a.isolated → x.2 ∈ b.isolated → y.1 < a.keys → y.2 < b.keys →
      (send x).1 = (send y).1 → x = y) : joint a b ≤ n := by
  have bound := Pairing.capacity (code := send)
    (distinct (List.nodup_range (n := a.keys)) (List.nodup_range (n := b.keys)))
    (distinct (show a.isolated.Nodup from List.nodup_range.filter _)
      (show b.isolated.Nodup from List.nodup_range.filter _))
    (by simp only [mem,List.mem_range]; exact fun x h y k => unique x y h.1 h.2 k.1 k.2)
    (by
      intro p hp
      obtain ⟨i,j⟩ := mem.mp hp
      exact mem.mpr ⟨(List.mem_filter.mp i).1,(List.mem_filter.mp j).1⟩)
    (by simp only [mem,List.mem_range]; exact fun x h y k => only x y h.1 h.2 k.1 k.2)
  rw [length,length,List.length_range,List.length_range,arithmetic ca cb] at bound
  omega

/-- Every table has an isolated empty report. Even after optimal joint
    coding more than half the key space remains in the first alphabet. -/
theorem above_half (ca : a.check = true) (cb : b.check = true) :
    a.keys * b.keys < 2 * joint a b := by
  have p := Nat.mul_pos (List.length_pos_of_mem (Table.counts ca).1)
    (List.length_pos_of_mem (Table.counts cb).1)
  rw [← arithmetic ca cb]
  omega

def Faithful (a : Table) (f : Nat → Fin n) :=
  ∀ i < a.keys, ∀ j < a.keys, f i = f j → i = j

def Respects (a : Table) (f : Nat → Fin n) :=
  ∀ i ∈ a.isolated, ∀ j < a.keys, f i = f j → i = j

private theorem raw {f : Nat → Fin n} (ok : Faithful a f) : a.keys ≤ n := by
  have nodup : ((List.range a.keys).map f).Nodup :=
    List.pairwise_map.mpr (List.nodup_range.imp_of_mem fun i j ne h =>
      ne (ok _ (List.mem_range.mp i) _ (List.mem_range.mp j) h))
  simpa using nodup.length_le_of_subset
    (show (List.range a.keys).map f ⊆ List.finRange n from fun x _ => List.mem_finRange x)

private theorem local_bound (ca : a.check = true) {f : Nat → Fin n} (old : Respects a f)
    (answer : Nat → Bool) (ok : ∀ i < a.keys, ∀ j < a.keys, f i = f j →
      answer i = answer j → i = j) : a.size ≤ n := by
  have bound := Pairing.capacity (code := fun i => (f i,answer i))
    (List.nodup_range (n := a.keys)) (show a.isolated.Nodup from List.nodup_range.filter _)
    (by simp only [List.mem_range,Prod.mk.injEq]; exact fun i hi j hj h => ok i hi j hj h.1 h.2)
    (fun _ h => (List.mem_filter.mp h).1)
    (fun i hi j hj => old i hi j (List.mem_range.mp hj))
  rw [List.length_range] at bound
  obtain ⟨_,_,_⟩ := Table.counts ca
  omega

def Identifies (a b : Table) (f : Nat → Fin m) (g : Nat → Fin n) (tell : Nat → Nat → Bool) :=
  ∀ i < a.keys, ∀ j < b.keys, ∀ k < a.keys, ∀ l < b.keys,
    f i = f k → g j = g l → tell i j = tell k l → i = k ∧ j = l

/-- Two collisions would give a rectangle of four inputs. Even three
    corners already require more than two answers. -/
theorem rectangle {f : Nat → Fin m} {g : Nat → Fin n} {tell : Nat → Nat → Bool}
    (ok : Identifies a b f g tell) : Faithful a f ∨ Faithful b g := by
  by_cases yes : ∃ i < a.keys, ∃ k < a.keys, f i = f k ∧ i ≠ k
  case neg =>
    left
    intro i hi k hk eq
    exact Classical.byContradiction fun ne => yes ⟨i,hi,k,hk,eq,ne⟩
  obtain ⟨i,hi,k,hk,eq,ne⟩ := yes
  right
  intro j hj l hl same
  have off : tell i j ≠ tell k j := fun h => ne (ok i hi j hj k hk j hj eq rfl h).1
  have other : tell i l ≠ tell k j := fun h => ne (ok i hi l hl k hk j hj eq same.symm h).1
  have two : ∀ x y z : Bool, x ≠ z → y ≠ z → x = y := by decide
  exact (ok i hi j hj i hi l hl rfl same (two _ _ _ off other)).2

/-- Count distinguishable pairs of first messages. Each observer
    may use any function of its own report. -/
theorem separate_minimum (ca : a.check = true) (cb : b.check = true)
    {f : Nat → Fin m} {g : Nat → Fin n} {tell : Nat → Nat → Bool}
    (left : Respects a f) (right : Respects b g) (ok : Identifies a b f g tell) :
    separate a b ≤ m * n := by
  have ha := List.mem_range.mp (List.mem_filter.mp (Table.counts ca).1).1
  have hb := List.mem_range.mp (List.mem_filter.mp (Table.counts cb).1).1
  rcases rectangle ok with h|h
  · apply Nat.le_trans (Nat.min_le_left _ _)
    exact Nat.mul_le_mul (raw h) (local_bound cb right (tell 0)
      fun j hj l hl eq bit => (ok 0 ha j hj 0 ha l hl rfl eq bit).2)
  apply Nat.le_trans (Nat.min_le_right _ _)
  exact Nat.mul_le_mul (local_bound ca left (fun i => tell i 0)
    fun i hi k hk eq bit => (ok i hi 0 hb k hk 0 hb eq rfl bit).1) (raw h)

/-- A local sender either passes its key through or sends the
    compiled first label. Only the latter needs to keep an answer. -/
def emit (a : Table) (full : Bool) (i : Nat) := if full then i else a.first i
def width (a : Table) (full : Bool) := if full then a.keys else a.size
def original (a : Table) (full : Bool) (m : Nat) := if full then a.first m else m
def restore (a : Table) (full : Bool) (m : Nat) (bit : Bool) :=
  if full then m else Pairing.decode a.slots m bit

theorem sender (ca : a.check = true) {i : Nat} (hi : i < a.keys) (full : Bool) :
    emit a full i < width a full ∧ original a full (emit a full i) = a.first i ∧
    restore a full (emit a full i) (a.bit i) = i := by
  cases full
  · exact ⟨(Table.lookup ca hi).1,rfl,(Table.lookup ca hi).2⟩
  exact ⟨hi,rfl,rfl⟩

def leftFull (a b : Table) := decide (a.keys * b.size ≤ a.size * b.keys)

theorem split_cost (a b : Table) :
    width a (leftFull a b) * width b (!leftFull a b) = separate a b := by
  by_cases h : a.keys * b.size ≤ a.size * b.keys <;>
    simp [width,separate,leftFull,Nat.min_def,h]

/-- With one key per subset, a fixed field even one bit shorter
    cannot carry the first message. -/
theorem field (ca : a.check = true) (cb : b.check = true) {i j bits : Nat}
    (ka : a.keys = 2^i) (kb : b.keys = 2^j)
    (fit : joint a b ≤ 2^bits) : i + j ≤ bits := by
  have lt := above_half ca cb
  rw [ka,kb,← Nat.pow_add] at lt
  apply Classical.byContradiction
  intro no
  have le : 2^(bits+1) ≤ (2:Nat)^(i+j) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  rw [Nat.pow_succ] at le
  omega

end Koto.Discovery.Placement
