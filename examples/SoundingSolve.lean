import SoundingSource

namespace Koto.Sounding
open Braid Facet
variable {X Q R : Type} {n : Nat}

structure Device (X Q R : Type) where
  queries : Cover Q
  replies : Cover R
  due : X → Bool
  move : X → Q → List (R × X)

structure Implements (d : Device X Q R) (g : Game X Q R) : Prop where
  promised : ∀ x, d.due x = g.due x
  exact : ∀ x q r y, (r,y) ∈ d.move x q ↔ g.step x q r y

def guess (d : Device X Q R) (xs : List X) :=
  match xs with
  | [] => false
  | x::_ => d.due x

def settled (d : Device X Q R) (xs : List X) :=
  xs.all fun x => d.due x == guess d xs

variable {g : Game X Q R} {d : Device X Q R} {xs : List X}

theorem settledIff (h : Implements d g) :
    settled d xs = true ↔ Uniform g (fun x => x ∈ xs) := by
  simp only [settled,List.all_eq_true,beq_iff_eq,h.promised]
  refine ⟨fun u => ⟨_,u⟩,?_⟩
  rintro ⟨b,u⟩
  cases xs with
  | nil => simp
  | cons x xs =>
    intro y hy
    exact (u y hy).trans ((u x List.mem_cons_self).symm.trans (h.promised x).symm)

variable [BEq R]

def branch (d : Device X Q R) (xs : List X) (q : Q) (r : R) :=
  (xs.flatMap fun x => d.move x q).filterMap fun e =>
    if e.1 == r then some e.2 else none

def seek (d : Device X Q R) (decideChild : List X → Bool) (xs : List X) :=
  d.queries.items.find? fun q =>
    d.replies.items.all fun r => decideChild (branch d xs q r)

/-- Failure is explicit. A fallback can be evaluated only in code
for an unsuccessful search. Success checks every reply first. -/
def solve (d : Device X Q R) : Nat → List X → Option (Code Q R)
  | 0, xs => if settled d xs then some (.give (guess d xs)) else none
  | n+1, xs =>
    if settled d xs then some (.give (guess d xs))
    else
      (seek d (fun ys => (solve d n ys).isSome) xs).map fun q =>
        .ask q fun r => (solve d n (branch d xs q r)).getD (.give false)

variable [LawfulBEq R]

theorem branchEq (h : Implements d g) (q : Q) (r : R) :
    (fun y => y ∈ branch d xs q r) = after g (fun x => x ∈ xs) q r := by
  funext y
  apply propext
  constructor
  · intro t
    obtain ⟨⟨a,z⟩,m,e⟩ := List.mem_filterMap.mp t
    obtain ⟨x,l,k⟩ := List.mem_flatMap.mp m
    simp at e
    obtain ⟨rfl,rfl⟩ := e
    exact ⟨x,l,(h.exact _ _ _ _).mp k⟩
  rintro ⟨x,l,k⟩
  exact List.mem_filterMap.mpr ⟨(r,y),List.mem_flatMap.mpr
    ⟨x,l,(h.exact _ _ _ _).mpr k⟩,by simp⟩

theorem complete (h : Implements d g) :
    (solve d n xs).isSome = true ↔ Win g n (fun x => x ∈ xs) := by
  induction n generalizing xs with
  | zero =>
    rw [zero,← settledIff h,solve]
    split <;> simp_all
  | succ n ih =>
    rw [round,← settledIff h,solve]
    split
    next yes => exact ⟨fun _ => .inl yes,fun _ => rfl⟩
    next no =>
      rw [or_iff_right no]
      let test := fun q => d.replies.items.all fun r => (solve d n (branch d xs q r)).isSome
      have ok (q) : test q = true ↔ ∀ r, Win g n (after g (fun x => x ∈ xs) q r) := by
        simp only [test,every,ih,branchEq h]
      cases e : d.queries.items.find? test with
      | some q =>
        have picked : seek d (fun ys => (solve d n ys).isSome) xs = some q := e
        rw [picked]
        exact ⟨fun _ => ⟨q,(ok q).mp (List.find?_some e)⟩,fun _ => rfl⟩
      | none =>
        have missed : seek d (fun ys => (solve d n ys).isSome) xs = none := e
        rw [missed]
        refine ⟨by simp,?_⟩
        rintro ⟨q,w⟩
        have k := List.find?_eq_none.mp e q (d.queries.full q)
        simp [(ok q).mpr w] at k

theorem compiled {p : Code Q R} (h : Implements d g) (e : solve d n xs = some p) :
    Fits n p ∧ ∀ x, x ∈ xs → Safe g p x := by
  have uniform {ys : List X} {b : Nat} (s : settled d ys = true) :
      Fits b (.give (guess d ys) : Code Q R) ∧
      ∀ x, x ∈ ys → Safe g (.give (guess d ys)) x := by
    refine ⟨by cases b <;> trivial,fun x a => ?_⟩
    exact (h.promised x).symm.trans (beq_iff_eq.mp (List.all_eq_true.mp s x a))
  induction n generalizing xs p with
  | zero =>
    rw [solve] at e
    split at e
    · cases e; exact uniform (by assumption)
    contradiction
  | succ n ih =>
    rw [solve] at e
    split at e
    · cases e; exact uniform (by assumption)
    cases f : seek d (fun ys => (solve d n ys).isSome) xs with
    | none => rw [f] at e; contradiction
    | some q =>
      rw [f] at e
      cases e
      have all := List.find?_some f
      have child (r) :
          let p := (solve d n (branch d xs q r)).getD (.give false)
          Fits n p ∧ ∀ y, after g (fun x => x ∈ xs) q r y → Safe g p y := by
        have t : (solve d n (branch d xs q r)).isSome = true :=
          List.all_eq_true.mp all r (d.replies.full r)
        obtain ⟨p,k⟩ := Option.isSome_iff_exists.mp t
        rw [k,← branchEq h]
        exact ih k
      exact ⟨fun r => (child r).1,askIff.mpr (fun r => (child r).2)⟩

end Koto.Sounding
