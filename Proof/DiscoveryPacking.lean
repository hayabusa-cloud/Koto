import Proof.DiscoveryFollowup

/-! Two independent batches, one later Boolean. A common observer
    can send the relative orientation of two ambiguous labels now.
    A singleton contributes no orientation. -/
namespace Koto.Discovery.Placement
open Replies Pairing

structure Table where
  labels : List Nat
  slots : Slots

namespace Table

def keys (t : Table) := t.labels.length
def size (t : Table) := t.slots.length
def first (t : Table) := label t.labels
def bit (t : Table) := answer t.labels t.slots
def double (t : Table) (m : Nat) := (entry t.slots m).1 != (entry t.slots m).2
def pairs (t : Table) := (List.range t.size).filter t.double
def isolated (t : Table) := (List.range t.keys).filter fun i => !t.double (t.first i)

/-- Structural facts about one compiled table. Isolation as a
    restriction on alternative senders is proved separately. -/
def check (t : Table) :=
  decide (0 ∈ t.isolated) && t.keys == t.size + t.pairs.length &&
  t.size == t.isolated.length + t.pairs.length &&
  (List.range t.keys).all fun i =>
    decide (t.first i < t.size) && decode t.slots (t.first i) (t.bit i) == i

variable {t : Table} {i : Nat}

theorem counts (ok : t.check = true) :
    0 ∈ t.isolated ∧ t.keys = t.size + t.pairs.length ∧
    t.size = t.isolated.length + t.pairs.length := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ok
  exact ⟨ok.1.1.1,ok.1.1.2,ok.1.2⟩

theorem binary_keys {ds : List Group} {allowed : List Event} {n : Nat}
    (one : Binary ds) (source : Pairing.check ds allowed t.labels t.slots n = true) :
    t.keys = 2 ^ ds.length := by
  have size : t.keys = width ds := by
    simp only [Pairing.check,Bool.and_eq_true,beq_iff_eq] at source
    exact source.1.1
  rw [size]
  clear source size
  induction ds with
  | nil => rfl
  | cons g gs ih =>
    have h := ih (fun u hu => one u (List.mem_cons_of_mem _ hu))
    rw [width,h,List.length_cons,Nat.pow_succ,Group.base,one g (by simp),Nat.mul_comm]

theorem lookup (ok : t.check = true) (h : i < t.keys) :
    t.first i < t.size ∧ decode t.slots (t.first i) (t.bit i) = i := by
  simp only [check,Bool.and_eq_true,List.all_eq_true,List.mem_range,decide_eq_true_eq,
    beq_iff_eq] at ok
  exact ok.2 _ h

theorem indifferent {m : Nat} (one : t.double m = false) (x y : Bool) :
    decode t.slots m x = decode t.slots m y := by
  simp only [double,bne_eq_false_iff_eq] at one
  cases x <;> cases y <;> simp [decode,one]

theorem forced {ds : List Group} {own allowed : List Event}
    {rs : List Notice.Route} {n j : Nat}
    (one : Binary ds) (layout : Layout rs own ds)
    (source : Pairing.check ds allowed t.labels t.slots n = true)
    (hi : i ∈ t.isolated) (hj : j < t.keys)
    (share : Snapshot.compatible ds own allowed i j = true) : i = j := by
  obtain ⟨idx,single⟩ := List.mem_filter.mp hi
  simp only [Pairing.check,Bool.and_eq_true,List.all_eq_true,List.mem_range,beq_iff_eq] at source
  have size : t.keys = width ds := source.1.1
  have inRange := List.mem_range.mp idx
  rw [size] at inRange hj
  have key := source.2 i inRange
  apply Pairing.forced one layout inRange hj _ share
  apply (self_iff one layout inRange).mp
  rw [← key.2]
  exact (indifferent (t := t) (m := t.first i) (by simpa using single)
    _ (t.bit i)).trans key.1.2

end Table

def joint (a b : Table) := a.size * b.size + a.pairs.length * b.pairs.length
def separate (a b : Table) := min (a.keys * b.size) (a.size * b.keys)

def extra (a b : Table) (x y : Nat) :=
  a.double (a.first x) && b.double (b.first y) && a.bit x != b.bit y

/-- The only extra rows are the pairs of double labels with opposite answers. -/
def encode (a b : Table) (x y : Nat) : Nat × Bool :=
  let i := a.first x
  let j := b.first y
  let m := if extra a b x y then
      a.size * b.size + (a.pairs.idxOf i * b.pairs.length + b.pairs.idxOf j)
    else i * b.size + j
  (m, if a.double i then a.bit x else b.bit y)

/-- Available to the original publishers before the second message. -/
def project (a b : Table) (m : Nat) :=
  if m < a.size * b.size then (m / b.size, m % b.size)
  else
    let k := m - a.size * b.size
    (a.pairs[k / b.pairs.length]?.getD 0, b.pairs[k % b.pairs.length]?.getD 0)

def read (a b : Table) (m : Nat) (bit : Bool) :=
  let ij := project a b m
  (decode a.slots ij.1 bit, decode b.slots ij.2 (if m < a.size * b.size then bit else !bit))

variable {a b : Table} {x y : Nat}

private theorem radix {i j w h : Nat} (hi : i < w) (hj : j < h) :
    i*h+j < w*h ∧ (i*h+j)/h = i ∧ (i*h+j)%h = j := by
  have pos : 0 < h := by omega
  refine ⟨Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj _) ?_,?_⟩
  · rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ hi
  rw [Nat.mul_comm i, Nat.mul_add_div pos, Nat.div_eq_of_lt hj,
    Nat.mul_add_mod, Nat.mod_eq_of_lt hj, Nat.add_zero]
  exact ⟨rfl,rfl⟩

theorem project_encode (ca : a.check = true) (cb : b.check = true)
    (hx : x < a.keys) (hy : y < b.keys) :
    let m := (encode a b x y).1
    m < joint a b ∧ project a b m = (a.first x,b.first y) ∧
      (m < a.size * b.size ↔ extra a b x y = false) := by
  have i := (Table.lookup ca hx).1
  have j := (Table.lookup cb hy).1
  by_cases diff : extra a b x y = true
  · have d := diff
    simp only [extra,Bool.and_eq_true] at d
    obtain ⟨⟨l,r⟩,_⟩ := d
    have p := List.idxOf_lt_length_of_mem (show a.first x ∈ a.pairs from
      List.mem_filter.mpr ⟨List.mem_range.mpr i,l⟩)
    have q := List.idxOf_lt_length_of_mem (show b.first y ∈ b.pairs from
      List.mem_filter.mpr ⟨List.mem_range.mpr j,r⟩)
    obtain ⟨lt,lhs,rhs⟩ := radix p q
    simp [encode,diff,joint,project,lt,lhs,rhs,List.getElem?_eq_getElem p,
      List.getElem?_eq_getElem q,List.getElem_idxOf]
    intro h
    omega
  obtain ⟨lt,lhs,rhs⟩ := radix i j
  have bound := Nat.lt_of_lt_of_le lt (Nat.le_add_right _ (a.pairs.length * b.pairs.length))
  simp [encode,diff,joint,project,lt,lhs,rhs,bound]

theorem decode_encode (ca : a.check = true) (cb : b.check = true)
    (hx : x < a.keys) (hy : y < b.keys) :
    let packet := encode a b x y
    read a b packet.1 packet.2 = (x,y) := by
  obtain ⟨_,proj,tag⟩ := project_encode ca cb hx hy
  have l := (Table.lookup ca hx).2
  have r := (Table.lookup cb hy).2
  simp only [read,proj,tag]
  by_cases hl : a.double (a.first x) = true
  · by_cases hr : b.double (b.first y) = true
    · cases u : a.bit x <;> cases v : b.bit y <;>
        simp [encode,hl,hr,extra,u,v] at l r ⊢ <;> exact ⟨l,r⟩
    have same := Table.indifferent (t := b) (m := b.first y) (by simpa using hr) (a.bit x) (b.bit y)
    simp [encode,hl,hr,extra,l,same,r]
  have same := Table.indifferent (t := a) (m := a.first x) (by simpa using hl) (b.bit y) (a.bit x)
  simp [encode,hl,extra,same,l,r]

end Koto.Discovery.Placement
