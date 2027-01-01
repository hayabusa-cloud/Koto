import Proof.Core

/-! One-shot events with positive prerequisites. Ignored attempts
leave no pending notification. State observations are completion
under arbitrary future attempts, including retries. -/
namespace Koto.Parallax

abbrev Mark (A : Type) := A → Bool
abbrev Rules (A : Type) := A → List A

variable {A S : Type}

def Closed (r : Rules A) (p : Mark A) :=
  ∀ a, p a = true → ∀ b ∈ r a, p b = true

def Incl (p q : Mark A) := ∀ a, p a = true → q a = true

def Top (r : Rules A) (xs : List A) :=
  ∀ before a after, xs = before ++ a :: after → r a ⊆ before

structure Schedule (r : Rules A) where
  order : List A
  all : ∀ a, a ∈ order
  top : Top r order

def bottom : Mark A := fun _ => false

variable [DecidableEq A] {r : Rules A} {p q : Mark A}

def step (r : Rules A) (p : Mark A) (a : A) : Mark A :=
  fun b => p b || (decide (b = a) && (r a).all p)

def run (r : Rules A) (p : Mark A) (xs : List A) := xs.foldl (step r) p

def Complete (p : Mark A) := ∀ a, p a = true

theorem advances (r : Rules A) (p : Mark A) (a : A) : Incl p (step r p a) := by
  intro b h
  simp [step,h]

theorem invariant (c : Closed r p) (a : A) : Closed r (step r p a) := by
  intro b hb i hi
  apply advances
  simp only [step,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hb
  rcases hb with old | ⟨rfl,h⟩
  · exact c b old i hi
  · exact h i hi

theorem sound (c : Closed r p) (xs : List A) : Closed r (run r p xs) := by
  induction xs generalizing p with
  | nil => exact c
  | cons a xs ih => exact ih (invariant c a)

theorem keeps (r : Rules A) (p : Mark A) (xs : List A) : Incl p (run r p xs) := by
  induction xs generalizing p with
  | nil => exact fun _ h => h
  | cons a xs ih => exact fun i h => ih _ _ (advances r p a i h)

theorem absent (r : Rules A) (p : Mark A) (xs : List A) (a : A) (h : a ∉ xs) :
    run r p xs a = p a := by
  induction xs generalizing p with
  | nil => rfl
  | cons b xs ih =>
    simp only [List.mem_cons,not_or] at h
    rw [show run r p (b::xs) = run r (step r p b) xs from rfl,ih _ h.2]
    simp [step,h.1]

theorem append (r : Rules A) (p : Mark A) (xs ys : List A) :
    run r p (xs ++ ys) = run r (run r p xs) ys := by simp [run]

omit [DecidableEq A] in
private theorem appendInduction {P : List A → Prop} (xs : List A) (nil : P [])
    (snoc : ∀ ds a, P ds → P (ds ++ [a])) : P xs := by
  rw [← List.reverse_reverse xs]
  induction xs.reverse with
  | nil => exact nil
  | cons a ds ih => rw [List.reverse_cons]; exact snoc _ _ ih

/-- Run the selected events of a topological order. Prerequisites may
already be paid or may be selected earlier in the same traversal. -/
theorem traverse (sch : Schedule r) (p want : Mark A)
    (ok : ∀ a, want a = true → ∀ b ∈ r a, p b = true ∨ want b = true) :
    run r p (sch.order.filter want) = fun i => p i || want i := by
  have aux (done todo : List A) (eq : sch.order = done ++ todo) (i : A) (mem : i ∈ done)
      (yes : want i = true) : run r p (done.filter want) i = true := by
    induction done using appendInduction generalizing todo i with
    | nil => simp at mem
    | snoc ds a ih =>
      have prefixEq : sch.order = ds ++ a :: todo := by simpa using eq
      have paid (b) (hb : b ∈ ds) (w : want b = true) :=
        ih (a::todo) prefixEq b hb w
      rw [List.filter_append,append]
      rcases List.mem_append.mp mem with here | last
      · exact keeps _ _ _ _ (paid i here yes)
      · obtain rfl := List.mem_singleton.mp last
        have can : (r i).all (run r p (ds.filter want)) = true := by
          apply List.all_eq_true.mpr
          intro b hb
          rcases ok i yes b hb with h | h
          · exact keeps _ _ _ _ h
          · exact paid b (sch.top _ _ _ prefixEq hb) h
        rw [show [i].filter want = [i] by simp [yes]]
        change step r (run r p (ds.filter want)) i i = true
        simp [step,can]
  funext i
  by_cases h : want i = true
  · simpa [h] using aux sch.order [] (by simp) i (sch.all i) h
  · rw [absent _ _ _ _ (by simp [h])]
    simp [Bool.eq_false_iff.mpr h]

abbrev Ideal (r : Rules A) := {p : Mark A // Closed r p}

def prefixWord (sch : Schedule r) (p : Mark A) := sch.order.filter p

def suffixWord (sch : Schedule r) (p : Mark A) := sch.order.filter fun a => !p a

theorem realize (sch : Schedule r) (h : Closed r p) :
    run r bottom (prefixWord sch p) = p := by
  unfold prefixWord
  rw [traverse sch bottom p (fun a ha b hb => .inr (h a ha b hb))]
  simp [bottom]

theorem residual (sch : Schedule r) (p q : Mark A) :
    Complete (run r q (suffixWord sch p)) ↔ Incl p q := by
  constructor
  · intro ok a ha
    rw [← absent r q (suffixWord sch p) a (by simp [suffixWord,ha])]
    exact ok a
  · intro sub
    unfold suffixWord
    rw [traverse sch q _ (by
      intro _ _ b _
      cases e : p b
      · exact .inr rfl
      · exact .inl (sub b e))]
    intro a
    cases e : p a
    · simp [e]
    · simp [sub a e]

theorem distinguish (sch : Schedule r) :
    (∀ xs, Complete (run r p xs) ↔ Complete (run r q xs)) ↔ p = q := by
  constructor
  · intro h
    have pq := (residual sch p q).mp ((h _).mp ((residual sch p p).mpr fun _ a => a))
    have qp := (residual sch q p).mp ((h _).mpr ((residual sch q q).mpr fun _ a => a))
    exact funext fun a => Bool.eq_iff_iff.mpr ⟨pq a,qp a⟩
  · rintro rfl _
    rfl

/-- An implementation may encode an execution prefix by any state.
A later observation can ask solely whether the whole job is finished. -/
def Implements (r : Rules A) (rep : List A → S → Prop) :=
  (∀ xs, ∃ s, rep xs s) ∧ ∃ read : S → List A → Prop,
    ∀ xs s, rep xs s → ∀ ys, read s ys ↔ Complete (run r bottom (xs ++ ys))

theorem minimal (sch : Schedule r) (S : Type) :
    (∃ rep : List A → S → Prop, Implements r rep) ↔
    ∃ code : Ideal r → S, Function.Injective code := by
  constructor
  · rintro ⟨rep,total,read,ok⟩
    let name (v : Ideal r) := prefixWord sch v.val
    let code (v : Ideal r) := (total (name v)).choose
    have future (v : Ideal r) (ys) :
        read (code v) ys ↔ Complete (run r v.val ys) := by
      rw [ok _ _ (total (name v)).choose_spec]
      unfold name
      rw [append,realize sch v.property]
    refine ⟨code,fun a b he => Subtype.ext ((distinguish sch).mp fun ys => ?_)⟩
    rw [← future a,← future b,he]
  · rintro ⟨code,inj⟩
    have start : Closed r bottom := by simp [Closed,bottom]
    let name (xs : List A) : Ideal r := ⟨run r bottom xs,sound start xs⟩
    let rep := fun xs s => code (name xs) = s
    refine ⟨rep,fun xs => ⟨_,rfl⟩,
      fun s ys => ∃ u, rep u s ∧ Complete (run r bottom (u ++ ys)),?_⟩
    intro xs s hx ys
    constructor
    · rintro ⟨u,hu,h⟩
      have eq : run r bottom u = run r bottom xs := congrArg Subtype.val (inj (hu.trans hx.symm))
      simpa only [run,List.foldl_append,show u.foldl (step r) bottom =
        xs.foldl (step r) bottom from eq] using h
    · exact fun h => ⟨_,hx,h⟩

/-- A complete suffix always exists. Any successful suffix has at least
as many attempts as the once-only list of remaining obligations. -/
theorem shortest (sch : Schedule r) (unique : sch.order.Nodup) (p : Mark A) (xs : List A)
    (done : Complete (run r p xs)) :
    Complete (run r p (suffixWord sch p)) ∧ (suffixWord sch p).length ≤ xs.length := by
  refine ⟨(residual sch p p).mpr (fun _ h => h),?_⟩
  have nd : (suffixWord sch p).Nodup := unique.filter _
  apply nd.length_le_of_subset
  intro a ha
  have need := (List.mem_filter.mp ha).2
  apply Classical.byContradiction
  intro miss
  have := done a
  rw [absent _ _ _ _ miss] at this
  simp [this] at need

namespace Word
variable {w : Nat}

def mask : List (Fin w) → BitVec w
  | [] => 0
  | a::xs => BitVec.twoPow w a.val ||| mask xs

def view (x : BitVec w) : Mark (Fin w) := fun i => x[i.val]

theorem member (xs : List (Fin w)) (i : Fin w) :
    (mask xs)[i.val] = true ↔ i ∈ xs := by
  induction xs with
  | nil => simp [mask]
  | cons a xs ih =>
    simp only [mask,BitVec.getElem_or,BitVec.getElem_twoPow,Bool.or_eq_true,
      decide_eq_true_eq,ih,List.mem_cons,Fin.ext_iff]

theorem test (x : BitVec w) (xs : List (Fin w)) :
    x &&& mask xs = mask xs ↔ xs.all (view x) = true := by
  rw [List.all_eq_true]
  constructor
  · intro h i hi
    have eq := congrArg (fun b : BitVec w => b[i.val]) h
    simpa [view,(member xs i).mpr hi] using eq
  · intro h
    apply BitVec.eq_of_getElem_eq
    intro i hi
    let j : Fin w := ⟨i,hi⟩
    by_cases yes : j ∈ xs
    · have bit : x[i] = true := h j yes
      simp [bit]
    · have bit : (mask xs)[i] = false := Bool.eq_false_iff.mpr (mt (member xs j).mp yes)
      simp [bit]

structure Op (w : Nat) where
  need : BitVec w
  set : BitVec w

def emit (r : Rules (Fin w)) (a : Fin w) : Op w :=
  ⟨mask (r a),BitVec.twoPow w a.val⟩

def fire (x : BitVec w) (op : Op w) :=
  if x &&& op.need = op.need then x ||| op.set else x

theorem correct (r : Rules (Fin w)) (a : Fin w) (x : BitVec w) :
    view (fire x (emit r a)) = step r (view x) a := by
  funext i
  simp only [view,fire,emit,step,test]
  by_cases yes : (r a).all (view x) = true
  · simp [yes,BitVec.getElem_twoPow,Fin.ext_iff] at *
  · simp [Bool.eq_false_iff.mpr yes] at *

def cost (x : BitVec w) : List (Op w) → Nat
  | [] => 0
  | op::ops => (if x &&& op.need = op.need then 3 else 2) + cost (fire x op) ops

def directCost (r : Rules (Fin w)) (p : Mark (Fin w)) : List (Fin w) → Nat
  | [] => 0
  | a::xs => (if (r a).all p then 3 else 2) + directCost r (step r p a) xs

/-- AND and equality, then one OR if enabled. No traversal of the
prerequisites remains in the target. Dispatch and transport are separate. -/
theorem specialize (r : Rules (Fin w)) (x : BitVec w) (xs : List (Fin w)) :
    let ops := xs.map (emit r)
    view (ops.foldl fire x) = run r (view x) xs ∧
    cost x ops = directCost r (view x) xs ∧ ops.length = xs.length := by
  induction xs generalizing x with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons a xs ih =>
    obtain ⟨s,c,_⟩ := ih (fire x (emit r a))
    rw [correct] at s c
    refine ⟨s,?_,List.length_map _⟩
    simp only [List.map_cons,cost,directCost,c]
    simp only [emit,test]

end Word
end Koto.Parallax
