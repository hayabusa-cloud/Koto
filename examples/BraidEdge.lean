import BraidPlace

/-! One initial witness for each observable source and operation
suffices even as the independent writer changes its local state. -/
namespace Koto.Braid
variable {S A V : Type}
variable {M : World S A V} {s q t : S} {a b : A} {u v w : List A}
variable {L R D E : Language A}

def Represents (M : World S A V) (s : S) (L D : Language A) :=
  ∀ u a, L (u ++ [a]) → ∃ w, D (w ++ [a]) ∧ Same M (reach M s u) (reach M s w)

theorem liftEdge (h : Slide M s b u) (p : Slide M s b w) (r : Slide M s b (w ++ [a]))
    (e : Same M (reach M s u) (reach M s w)) : Slide M s b (u ++ [a]) := by
  have j := h.2.2.symm.trans ((e.next b).trans p.2.2)
  obtain ⟨ans,last,final⟩ := r
  rw [repliesAppend,repliesAppend,p.1] at ans
  rw [reachAppend] at last
  rw [reachAppend,reachAppend] at final
  rw [Slide,repliesAppend,repliesAppend,h.1,reachAppend,reachAppend]
  exact ⟨congrArg (_ ++ ·) ((e [a]).trans ((List.append_cancel_left ans).trans (j [a]).symm)),
    ((e.reach [a]).answer b).trans last,
    ((e.reach [a]).next b).trans (final.trans (j.reach [a]).symm)⟩

theorem representStep (cl : Prefixes L) (cd : Prefixes D) (rep : Represents M s L D)
    (p : Permit M D s b) : Permit M L s b := by
  intro u
  have all (r : List A) : L r.reverse → Slide M s b r.reverse := by
    induction r with
    | nil => exact fun _ => ⟨rfl,rfl,.refl _ _⟩
    | cons a r ih =>
      rw [List.reverse_cons]
      intro m
      obtain ⟨w,d,e⟩ := rep _ _ m
      exact liftEdge (ih (cl _ _ m)) (p _ (cd _ _ d)) (p _ d) e
  simpa using all u.reverse

theorem transportEdges (cl : Prefixes L) (cd : Prefixes D) (rep : Represents M s L D)
    (h : Local M L s v) (p : Local M D s v) : Represents M (reach M s v) L D := by
  intro u a m
  obtain ⟨w,d,e⟩ := rep _ _ m
  exact ⟨w,d,((h.apart cl).exchange (cl _ _ m)).symm.trans
    ((e.reach v).trans ((p.apart cd).exchange (cd _ _ d)))⟩

/-- Coverage at the fork remains sufficient throughout all admitted futures. -/
theorem compress (cl : Prefixes L) (cd : Prefixes D) (sub : Below D L)
    (rep : Represents M s L D) : dual M s L = dual M s D := by
  funext v
  apply propext
  refine ⟨antitone sub _,?_⟩
  induction v generalizing s with
  | nil => exact fun _ => trivial
  | cons b v ih =>
    intro h
    have p := representStep cl cd rep h.1
    have r : Represents M (M.next s b) L D :=
      transportEdges (v:=[b]) cl cd rep ⟨p,trivial⟩ ⟨h.1,trivial⟩
    exact ⟨p,ih r h.2⟩

theorem compressedPolicy (cl : Prefixes L) (cd : Prefixes D) (sub : Below D L)
    (rep : Represents M s L D) (cr : Prefixes R) :
    Compatible M s L R ↔ Compatible M s D R := by
  rw [greatest cl cr,greatest cd cr]
  change Below R (dual M s L) ↔ Below R (dual M s D)
  rw [compress cl cd sub rep]

end Koto.Braid
