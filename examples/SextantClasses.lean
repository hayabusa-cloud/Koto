import SextantSize

namespace Koto.Sextant

variable {s : Nat} {Y : Type}

/-- Only test is computational. The denotation can quantify over an
infinite space of private histories. -/
structure Comparison (f : Fin s → Y) where
  test : Fin s → Fin s → Bool
  correct : ∀ x y, test x y = true ↔ f x = f y

structure Classes (f : Fin s → Y) where
  count : Nat
  send : Fin s → Fin count
  rep : Fin count → Fin s
  recover : ∀ x, f (rep (send x)) = f x
  onto : ∀ i, send (rep i) = i
  separate : ∀ x y, f x = f y → send x = send y

namespace Comparison
variable {f : Fin s → Y} (c : Comparison f)

def first (x : Fin s) := ((List.finRange s).find? (c.test x)).getD x

theorem found (x : Fin s) :
    (List.finRange s).find? (c.test x) = some (c.first x) := by
  unfold first
  cases h : (List.finRange s).find? (c.test x) with
  | some => rfl
  | none => exact False.elim ((List.find?_eq_none.mp h x (List.mem_finRange x))
      ((c.correct x x).mpr rfl))

theorem sameFirst (x : Fin s) : f (c.first x) = f x :=
  ((c.correct _ _).mp (List.find?_some (c.found x))).symm

theorem equalFirst (x y : Fin s) (h : f x = f y) : c.first x = c.first y := by
  have eq : c.test x = c.test y := by
    funext z
    exact Bool.eq_iff_iff.mpr (by rw [c.correct,c.correct,h])
  have e := c.found x
  rw [eq,c.found] at e
  exact (Option.some.inj e).symm

def roots := (List.finRange s).filter (fun x => c.first x == x)

theorem inRoots (x : Fin s) : c.first x ∈ c.roots :=
  List.mem_filter.mpr ⟨List.mem_finRange _,beq_iff_eq.mpr (c.equalFirst _ _ (c.sameFirst x))⟩

def classes : Classes f where
  count := c.roots.length
  send x := ⟨_,List.idxOf_lt_length_of_mem (c.inRoots x)⟩
  rep := c.roots.get
  recover x := by
    have := List.idxOf_lt_length_of_mem (c.inRoots x)
    change f c.roots[c.roots.idxOf (c.first x)] = f x
    rw [List.getElem_idxOf]
    exact c.sameFirst x
  onto i := by
    have nd : c.roots.Nodup := (List.nodup_finRange s).sublist List.filter_sublist
    have e : c.first (c.roots.get i) = c.roots.get i :=
      beq_iff_eq.mp (List.mem_filter.mp (List.get_mem c.roots i)).2
    apply Fin.ext
    change c.roots.idxOf (c.first (c.roots.get i)) = i.val
    rw [e]
    exact nd.idxOf_getElem _ i.isLt
  separate x y h := Fin.ext (congrArg c.roots.idxOf (c.equalFirst _ _ h))

end Comparison
end Koto.Sextant
