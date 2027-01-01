import LookoutLink

/-! A finite front end. The author supplies the result function and the
admissible worlds. All branch tests are inferred, including obstructions. -/
namespace Koto.Lookout

variable {W I R Y Z : Type} {P B : W → Prop} {a : W → I → R} {f : W → Y}
  {w v : W} {i : I} {xs ys : List I}

variable [DecidableEq I] [DecidableEq R] [DecidableEq Y]
  {worlds us : List W} {order : List I} {d : Y ⊕ I}

/-- A finite menu turns universal necessity into a search for a witness.
Always use the original private domain for this search. -/
def required (worlds : List W) (order : List I) (a : W → I → R) (f : W → Y)
    (w : W) (i : I) : Bool :=
  worlds.any fun v => decide (f w ≠ f v) &&
    order.all fun j => decide (j = i ∨ a w j = a v j)

theorem required_iff (full : ∀ j, j ∈ order) :
    required worlds order a f w i = true ↔ Need (· ∈ worlds) a f w i := by
  rw [covered (xs:=order.filter (· != i)) (fun j n => by simp [full j,n]) (by simp)]
  simp only [required,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
  constructor
  · rintro ⟨u,m,d,e⟩
    exact ⟨u,m,fun j n => (e j (full j)).resolve_left n,d⟩
  · rintro ⟨u,m,e,d⟩
    exact ⟨u,m,d,fun j _ => if n : j = i then Or.inl n else Or.inr (e j n)⟩

def candidate (worlds : List W) (order : List I) (a : W → I → R) (f : W → Y)
    (us : List W) (w : W) (i : I) :=
  (us.any fun u => decide (a u i ≠ a w i)) &&
    us.all fun u => required worlds order a f u i

theorem varies_iff (m : w ∈ us) :
    Varies (· ∈ us) f ↔ ∃ v, v ∈ us ∧ f v ≠ f w := by
  constructor
  · rintro ⟨x,y,b,c,d⟩
    by_cases h : f x = f w
    · exact ⟨y,c,fun e => d (h.trans e.symm)⟩
    · exact ⟨x,b,h⟩
  · rintro ⟨x,b,d⟩
    exact ⟨x,w,b,m,d⟩

theorem candidate_iff (m : w ∈ us) (full : ∀ j, j ∈ order) :
    candidate worlds order a f us w i = true ↔ Split (· ∈ worlds) a f (· ∈ us) i := by
  simp only [candidate,Bool.and_eq_true,List.any_eq_true,decide_eq_true_eq,List.all_eq_true,
    required_iff full,Split,varies_iff m]
  exact and_comm

def inspect (worlds : List W) (order : List I) (a : W → I → R) (f : W → Y)
    (us : List W) : Option (Y ⊕ I) :=
  match us with
  | [] => none
  | w :: _ =>
    if us.all (fun u => decide (f u = f w)) then some (.inl (f w))
    else (order.find? (candidate worlds order a f us w)).map Sum.inr

theorem inspectSound (full : ∀ j, j ∈ order) (ok : inspect worlds order a f us = some d) :
    Law (· ∈ worlds) a f (· ∈ us) d := by
  cases us with
  | nil => contradiction
  | cons w l =>
    simp only [inspect] at ok
    split at ok
    next h =>
      cases ok
      exact fun u m => (of_decide_eq_true (List.all_eq_true.mp h u m)).symm
    next =>
      obtain ⟨j,h,rfl⟩ := Option.map_eq_some_iff.mp ok
      exact (candidate_iff (List.mem_cons_self : w ∈ w::l) full).mp (List.find?_some h)

def Good (worlds : List W) (a : W → I → R) (f : W → Y) (us : List W) :=
  ∀ B : W → Prop, (∀ u, B u → u ∈ us) → Varies B f → ∃ i, Split (· ∈ worlds) a f B i

theorem inspectTotal (full : ∀ j, j ∈ order) (nonempty : us ≠ [])
    (good : Good worlds a f us) : ∃ d, inspect worlds order a f us = some d := by
  cases us with
  | nil => contradiction
  | cons w l =>
    simp only [inspect]
    split
    · exact ⟨_,rfl⟩
    next h =>
      have diff : Varies (· ∈ w::l) f := by
        apply Classical.byContradiction
        intro n
        exact h (List.all_eq_true.mpr fun u m => decide_eq_true (Classical.byContradiction
          fun d => n ⟨u,w,m,List.mem_cons_self,d⟩))
      obtain ⟨i,b⟩ := good _ (fun _ t => t) diff
      have ok := (candidate_iff (List.mem_cons_self : w ∈ w::l) full).mpr b
      cases e : order.find? (candidate worlds order a f (w::l) w) with
      | none =>
        have ne := List.find?_eq_none.mp e i (full i)
        simp [ok] at ne
      | some j => exact ⟨_,rfl⟩

def narrow (us : List W) (a : W → I → R) (i : I) (r : R) :=
  us.filter fun u => decide (a u i = r)

omit [DecidableEq I] [DecidableEq Y] in
theorem memNarrow {r : R} : w ∈ narrow us a i r ↔ w ∈ us ∧ a w i = r := by
  simp [narrow]

omit [DecidableEq I] [DecidableEq Y] in
theorem descend (split : Split (· ∈ worlds) a f (· ∈ us) i)
    (child : ∀ u, u ∈ us → Good worlds a f (narrow us a i (a u i))) :
    Good worlds a f us := by
  intro D sub d
  by_cases h : Varies D (fun t => a t i)
  · exact ⟨i,fun u b => split.1 u (sub _ b),h⟩
  · obtain ⟨u,v,m,n,e⟩ := d
    exact child u (sub _ m) D (fun t b => memNarrow.mpr ⟨sub t b,
      Classical.byContradiction fun z => h ⟨t,u,b,m,z⟩⟩) ⟨u,v,m,n,e⟩

end Koto.Lookout
