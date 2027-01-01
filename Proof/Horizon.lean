import Proof.Lifetime

/-! Realization of a merge of persistent streams. The source semantics
is a common version covering every input and present if nonempty. The
target selects a reference using cached depths only. -/
namespace Koto.Horizon
variable {I A : Type}

abbrev Head (I : Type) := Option (I × Nat)

def prefer : Head I → Head I → Head I
  | none, t => t
  | s, none => s
  | some (i,m), some (j,n) => if m < n then some (j,n) else some (i,m)

theorem group (x y z : Head I) : prefer (prefer x y) z = prefer x (prefer y z) := by
  cases x <;> cases y <;> cases z <;> simp [prefer] <;> grind

/-- The instruction language has no payload read or copy. A continuation
can choose which descriptor to inspect based on the depths it has seen. -/
inductive Code (I : Type) where
  | halt (out : Head I)
  | load (key : I) (next : Nat → Code I)

def run (depth : I → Nat) : Code I → Head I × List I
  | .halt out => (out,[])
  | .load i k => let r := run depth (k (depth i)); (r.1,i :: r.2)

def emit : List I → Head I → Code I
  | [], h => .halt h
  | i :: tail, h => .load i (fun n => emit tail (prefer h (some (i,n))))

def best (depth : I → Nat) : List I → Head I
  | [] => none
  | i :: tail => prefer (some (i,depth i)) (best depth tail)

variable {depth : I → Nat} {xs : List I} {v : List A} {store : I → List A}

theorem exact_run (depth : I → Nat) (xs : List I) (h : Head I) :
    run depth (emit xs h) = (prefer h (best depth xs),xs) := by
  induction xs generalizing h with
  | nil => cases h <;> rfl
  | cons i tail ih => simp only [run,emit,ih,group,best]

theorem fusion (depth : I → Nat) (xs ys : List I) :
    best depth (xs ++ ys) = prefer (best depth xs) (best depth ys) := by
  induction xs with
  | nil => rfl
  | cons i xs ih => simp only [List.cons_append,best,ih,group]

def height : Head I → Nat
  | none => 0
  | some (_,n) => n

theorem winner (depth : I → Nat) (xs : List I) :
    (∀ i n, best depth xs = some (i,n) → i ∈ xs ∧ depth i = n) ∧
    ∀ i ∈ xs, depth i ≤ height (best depth xs) := by
  induction xs with
  | nil => simp [best]
  | cons i xs ih =>
    obtain ⟨mem,upper⟩ := ih
    rw [best]
    cases h : best depth xs with
    | none =>
      rw [h] at upper
      simp only [prefer,height] at *
      grind
    | some j =>
      obtain ⟨j,n⟩ := j
      have mh := mem _ _ h
      rw [h] at upper
      simp only [prefer,height] at *
      split <;> grind [height]

def read (store : I → List A) : Head I → List A
  | none => []
  | some (i,_) => store i

structure Merge (store : I → List A) (xs : List I) (v : List A) : Prop where
  within : ∀ i ∈ xs, (store i).IsSuffix v
  source : v ≠ [] → ∃ i ∈ xs, store i = v

theorem realize (cache : ∀ i ∈ xs, (store i).length = depth i) (ok : Merge store xs v) :
    read store (run depth (emit xs none)).1 = v := by
  rw [exact_run]
  change read store (best depth xs) = v
  obtain ⟨mem,upper⟩ := winner depth xs
  have bound : v.length ≤ height (best depth xs) := by
    by_cases e : v = []
    · simp [e]
    obtain ⟨i,hi,eq⟩ := ok.source e
    rw [← eq,cache i hi]
    exact upper _ hi
  cases h : best depth xs with
  | none =>
    rw [h] at bound
    have eq : v.length = 0 := Nat.eq_zero_of_le_zero bound
    exact (List.length_eq_zero_iff.mp eq).symm
  | some p =>
    obtain ⟨i,n⟩ := p
    obtain ⟨hi,eq⟩ := mem _ _ h
    rw [h] at bound
    have pref := ok.within i hi
    exact pref.eq_of_length (Nat.le_antisymm pref.length_le (by rw [cache _ hi,eq]; exact bound))

theorem resume (a : A) (cache : ∀ i ∈ xs, (store i).length = depth i)
    (ok : Merge store xs v) : a :: read store (run depth (emit xs none)).1 = a :: v := by
  rw [realize cache ok]

/-- An unread header can be changed without affecting a deterministic
execution, even one with adaptive addressing. -/
theorem replay (code : Code I) {other : I → Nat}
    (same : ∀ i ∈ (run depth code).2, other i = depth i) : run other code = run depth code := by
  induction code with
  | halt => rfl
  | load i k ih =>
    simp only [run] at same ⊢
    rw [same i (by simp),ih (depth i) (fun j hj => same j (List.mem_cons_of_mem _ hj))]

/-- Any selector returning a maximal cached depth for arbitrary independent
headers must inspect every participating identity. -/
theorem lower (code : Code I)
    (correct : ∀ d : I → Nat, height (run d code).1 = height (best d xs))
    (input : I → Nat) : ∀ i ∈ xs, i ∈ (run input code).2 := by
  classical
  intro i hi
  apply Classical.byContradiction
  intro miss
  let other := fun j => if j = i then height (run input code).1 + 1 else input j
  have same : run other code = run input code := by
    apply replay
    intro j hj
    exact ite_eq_right (show j ≠ i by rintro rfl; contradiction)
  have bound := (winner other xs).2 i hi
  rw [← correct,same] at bound
  simp [other] at bound
  omega

/-- Even a losing reference can still be borrowed by a host request. -/
theorem retention {loans : Lifetime.Loans} {s last : Lifetime.State}
    {events : List Lifetime.Event} {k : Lifetime.Key} {resource : Sequence.Resource}
    (runHost : Lifetime.Run loans s events last) (safe : Lifetime.Safe loans s)
    (live : k ∈ s.live) (borrowed : resource ∈ loans k)
    (pending : Lifetime.Event.cqe k false ∉ events)
    (cache : ∀ i ∈ xs, (store i).length = depth i) (ok : Merge store xs v) :
    read store (run depth (emit xs none)).1 = v ∧ resource ∉ last.retired :=
  ⟨realize cache ok,fun released =>
    pending (Lifetime.retirement_requires_terminal runHost safe live borrowed released)⟩

/-- A checked boundary for inputs without a common origin proof. This
path inspects payloads. The check can be erased for coherent inputs. -/
def checked [DecidableEq A] (store : I → List A) (xs : List I) : Option (List A) :=
  let v := read store (run (fun i => (store i).length) (emit xs none)).1
  if ∀ i ∈ xs, (store i).IsSuffix v then some v else none

theorem accepts [DecidableEq A] : checked store xs = some v ↔ Merge store xs v := by
  unfold checked
  dsimp only
  constructor
  · split
    · rename_i valid
      intro eq
      cases eq
      refine ⟨valid,?_⟩
      rw [exact_run]
      let d := fun i => (store i).length
      change read store (best d xs) ≠ [] → ∃ i ∈ xs, store i = read store (best d xs)
      cases h : best d xs with
      | none => exact fun ne => (ne rfl).elim
      | some pair =>
        obtain ⟨i,n⟩ := pair
        exact fun _ => ⟨i,((winner d xs).1 _ _ h).1,rfl⟩
    · intro h; contradiction
  · intro ok
    rw [realize (fun _ _ => rfl) ok,ite_eq_left ok.within]

end Koto.Horizon
