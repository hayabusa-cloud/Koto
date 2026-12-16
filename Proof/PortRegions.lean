import Proof.PortCapacity

/-! For a region A, keep the total minus the capacity outside A.
    Strict drops when deleting singletons give the possible classes.
    Only one of the two previous bit sets is needed at a retirement. -/

namespace Koto.Port.Cut.Handoff.Receipts

def outside (a : Mask) : Mask := fun i => !(a i)
def minus (a c : Mask) := inter a (outside c)
def Apart (a b : Mask) := ∀ i, a i = true → b i = false

structure Cell where
  count : Nat
  bits : Mask

namespace Cell

def nil : Cell := ⟨0,empty⟩
def merge (p q : Cell) : Cell := ⟨p.count + q.count,union p.bits q.bits⟩
def issue (p : Cell) (i : Nat) : Cell :=
  ⟨p.count + 1,union p.bits (single i)⟩

/-- A tie in the counts takes the smaller region's bits. -/
def retire (p q : Cell) : Cell :=
  if q.count + 1 < p.count then ⟨p.count - 1,p.bits⟩ else q

@[ext] theorem ext {p q : Cell} (c : p.count = q.count) (b : ∀ i, p.bits i = q.bits i) :
    p = q := by
  cases p; cases q; congr; exact funext b

end Cell

namespace Capacity

def floor (r : Capacity) (a : Mask) := r.atSet full - r.atSet (outside a)
def row (r : Capacity) (a : Mask) : Cell :=
  ⟨r.floor a,fun i => decide (r.floor (minus a (single i)) < r.floor a)⟩

variable {r : Capacity} {a b c : Mask}

theorem floor_mono (law : r.Lawful) (sub : Sub a b) : r.floor a ≤ r.floor b := by
  have back : Sub (outside b) (outside a) := by
    intro i; simp [outside]; have := sub i; grind
  exact Nat.sub_le_sub_left (law.mono back) _

theorem floor_super (law : r.Lawful) (a b : Mask) :
    r.floor a + r.floor b ≤ r.floor (inter a b) + r.floor (union a b) := by
  have all (x : Mask) := law.mono (a := x) (b := full) (by simp [Sub,full])
  have t := law.submod (outside a) (outside b)
  have ho : outside (inter a b) = union (outside a) (outside b) := by
    funext i; simp only [outside,inter,union]; cases a i <;> cases b i <;> rfl
  have hi : outside (union a b) = inter (outside a) (outside b) := by
    funext i; simp only [outside,inter,union]; cases a i <;> cases b i <;> rfl
  have := all (outside a)
  have := all (outside b)
  unfold floor
  rw [ho,hi]
  omega

theorem minus_sub (a c : Mask) : Sub (minus a c) a := fun _ h => (Bool.and_eq_true_iff.mp h).1

theorem bits_mono (law : r.Lawful) (sub : Sub b a) : Sub (r.row b).bits (r.row a).bits := by
  intro i hit
  simp only [row,decide_eq_true_eq] at hit ⊢
  have sup := floor_super law (minus a (single i)) b
  have eq : inter (minus a (single i)) b = minus b (single i) := by
    funext j
    have := sub j
    simp only [inter,minus,outside]
    cases ea : a j <;> cases eb : b j <;> cases single i j <;> first | rfl | grind
  rw [eq] at sup
  have le := floor_mono law (a := union (minus a (single i)) b) (b := a) (by
    intro j h; exact (Bool.or_eq_true_iff.mp h).elim (minus_sub a _ j) (sub j))
  omega

theorem floor_add (law : r.Lawful) (i) (a : Mask) :
    (r.add i).floor a = r.floor a + if a i then 1 else 0 := by
  have := law.mono (a := outside a) (b := full) (by simp [Sub,full])
  simp only [floor,add,full,↓reduceIte]
  rw [show outside a i = !a i from rfl]
  cases a i <;> simp <;> omega

theorem row_add (law : r.Lawful) (i) (a : Mask) :
    (r.add i).row a = if a i then (r.row a).issue i else r.row a := by
  apply Cell.ext
  · cases hi : a i <;> simp [Cell.issue,row,floor_add law,hi]
  · intro j
    have le := floor_mono law (minus_sub a (single j))
    have mem : minus a (single j) i = (a i && !(i == j)) := rfl
    by_cases e : j = i
    · subst j
      cases hi : a i <;> simp [Cell.issue,row,union,floor_add law,hi,mem,single] <;> omega
    · cases hi : a i <;> simp [Cell.issue,row,union,floor_add law,hi,mem,single,e,Ne.symm e]

theorem floor_take (law : r.Lawful) (pos : 0 < r.atSet c) (a : Mask) :
    (r.take c).floor a = max (r.floor a - 1) (r.floor (minus a c)) := by
  have all := law.mono (a := c) (b := full) (by simp [Sub,full])
  have someC := law.mono (a := c) (b := union (outside a) c) (by simp [Sub,union]; grind)
  have eq : outside (minus a c) = union (outside a) c := by
    funext i; simp only [outside,minus,inter,union]; cases a i <;> cases c i <;> rfl
  have un : union full c = full := by funext; simp [union,full]
  simp only [floor,take,un,eq]
  omega

theorem row_take (law : r.Lawful) (pos : 0 < r.atSet c) (a : Mask) :
    (r.take c).row a = (r.row a).retire (r.row (minus a c)) := by
  apply Cell.ext
  · simp only [Cell.retire,row,floor_take law pos]
    by_cases z : r.floor (minus a c) + 1 < r.floor a <;> simp [z] <;> omega
  · intro i
    have small := floor_mono law (minus_sub (minus a c) (single i))
    have monotone := bits_mono law (minus_sub a c) i
    simp only [row,decide_eq_true_eq] at monotone
    have commute : minus (minus a (single i)) c = minus (minus a c) (single i) := by
      funext; simp [minus,inter,Bool.and_right_comm]
    simp only [row,Cell.retire,floor_take law pos,commute]
    by_cases z : r.floor (minus a c) + 1 < r.floor a <;> simp [z] <;> omega

end Capacity

def Separate (a b : Mask) (h : History) : Prop :=
  Apart a b ∧ ∀ ms, .retire ms ∈ h → Apart a (group ms) ∨ Apart b (group ms)

namespace Separate

variable {a b : Mask} {h : History}

theorem shrink {c d : Mask} (sep : Separate a b h) (left : Sub c a)
    (right : Sub d b) : Separate c d h := by
  refine ⟨?_,fun ms mem => ?_⟩
  · intro i hi
    have := sep.1 i (left i hi)
    have := right i
    grind
  · exact (sep.2 ms mem).imp (fun g i hi => g i (left i hi)) (fun g i hi => g i (right i hi))

private theorem back {e} (sep : Separate a b (h ++ [e])) : Separate a b h :=
  ⟨sep.1,fun ms mem => sep.2 ms (List.mem_append_left _ mem)⟩

private theorem diff (a b c : Mask) :
    minus (union a b) c = union (minus a c) (minus b c) := by
  funext i; simp only [minus,union,inter,outside]
  cases a i <;> cases b i <;> cases c i <;> rfl

private theorem fixed {a c : Mask} (p : Apart a c) : minus a c = a := by
  funext i
  cases e : a i with
  | true => simp [minus,inter,outside,e,p i e]
  | false => simp [minus,inter,e]

theorem add (sep : Separate a b h) (ok : (capacity h).ok = true) :
    (capacity h).floor (union a b) = (capacity h).floor a + (capacity h).floor b := by
  induction h using snoc_induction generalizing a b with
  | base => rfl
  | step h e ih =>
    rw [next] at ok ⊢
    cases e with
    | send i =>
      have law := (capacity_complete h ok).1
      have eq := ih sep.back ok
      have miss := sep.1 i
      simp only [Capacity.step,Capacity.floor_add law,eq]
      rw [show union a b i = (a i || b i) from rfl]
      cases ha : a i <;> cases hb : b i <;> simp <;> first | omega | grind
    | retire ms =>
      simp only [Capacity.step,Capacity.take,Bool.and_eq_true,decide_eq_true_eq] at ok
      have law := (capacity_complete h ok.1).1
      have eq := ih sep.back ok.1
      have da := Capacity.minus_sub a (group ms)
      have db := Capacity.minus_sub b (group ms)
      have smaller := ih (sep.back.shrink da db) ok.1
      have la := Capacity.floor_mono law da
      have lb := Capacity.floor_mono law db
      simp only [Capacity.step,Capacity.floor_take law ok.2,eq,diff,smaller]
      rcases sep.2 ms (by simp) with l | r
      · rw [fixed l]; omega
      · rw [fixed r]; omega

theorem merge (sep : Separate a b h) (ok : (capacity h).ok = true) :
    (capacity h).row (union a b) = ((capacity h).row a).merge ((capacity h).row b) := by
  apply Cell.ext
  · exact sep.add ok
  · intro i
    have law := (capacity_complete h ok).1
    have da := Capacity.minus_sub a (single i)
    have db := Capacity.minus_sub b (single i)
    have la := Capacity.floor_mono law da
    have lb := Capacity.floor_mono law db
    change decide (_ < _) = (decide (_ < _) || decide (_ < _))
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,Bool.or_eq_true,sep.add ok,diff,(sep.shrink da db).add ok]
    omega

end Separate

def Within (n : Nat) (h : History) := ∀ i, .send i ∈ h → i < n

theorem within_sets {h : History} {n} (bound : Within n h) {a b : Mask}
    (agree : ∀ i, i < n → a i = b i) : (capacity h).atSet a = (capacity h).atSet b := by
  induction h using snoc_induction generalizing a b with
  | base => rfl
  | step h e ih =>
    have prev : Within n h := fun i m => bound i (List.mem_append_left _ m)
    rw [next]
    cases e with
    | send i => simp only [Capacity.step,Capacity.add,ih prev agree,agree i (bound i (by simp))]
    | retire ms =>
      have eq : ∀ i, i < n → union a (group ms) i = union b (group ms) i :=
        fun i hi => by simp [union,agree i hi]
      simp only [Capacity.step,Capacity.take,ih prev agree,ih prev eq]

/-- The count gap at the root is the maximum number of live occurrences in c. -/
theorem top_gap {h : History} {n} (bound : Within n h) (ok : (capacity h).ok = true) (c : Mask) :
    let a := group (List.range n)
    (capacity h).floor a - (capacity h).floor (minus a c) = (capacity h).atSet c := by
  have law := (capacity_complete h ok).1
  have top := law.mono (a := c) (b := full) (by simp [Sub,full])
  have eq := within_sets bound (a := outside (group (List.range n))) (b := empty)
    (by intro i hi; simp [outside,group,hi,empty])
  have eq' := within_sets bound (a := outside (minus (group (List.range n)) c)) (b := c)
    (by intro i hi; simp [minus,inter,outside,group,hi])
  simp only [Capacity.floor,eq,eq',law.zero]
  omega

theorem top_drop {h : History} {n} (bound : Within n h) (ok : (capacity h).ok = true) (c : Mask) :
    let a := group (List.range n)
    (capacity h).floor (minus a c) < (capacity h).floor a ↔ 0 < (capacity h).atSet c := by
  have gap := top_gap bound ok c
  dsimp only at gap ⊢
  omega

end Koto.Port.Cut.Handoff.Receipts
