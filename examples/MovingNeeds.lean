import Init

/-! Determine the input contacts required by a deposit. Each expression
depends on a finite set, with no bound on the world or value types. -/
namespace Koto.MovingNeeds
variable {A V W Z : Type}

abbrev Grant (A : Type) := A → Prop
def Agree (r : Grant A) (u v : A → V) := ∀ i, r i → u i = v i
def Reads (f : (A → V) → W) (r : Grant A) := ∀ u v, Agree r u v → f u = f v
def Local (f : (A → V) → W) := ∃ xs : List A, Reads f (· ∈ xs)

def Need (f : (A → V) → W) (i : A) : Prop :=
  ∃ u v, Agree (· ≠ i) u v ∧ f u ≠ f v

theorem necessary {f : (A → V) → W} {r : Grant A} (ok : Reads f r) :
    ∀ i, Need f i → r i := by
  rintro i ⟨u,v,agree,diff⟩
  exact Classical.byContradiction fun miss =>
    diff (ok u v fun j h => agree _ fun eq => miss (eq ▸ h))

theorem restrict {f : (A → V) → W} (xs : List A) (r : Grant A)
    (old : Reads f (fun i => i ∈ xs ∨ r i)) :
    Reads f (fun i => Need f i ∨ r i) := by
  classical
  induction xs generalizing r with
  | nil =>
    intro u v eq
    exact old u v fun i h => eq i (.inr (h.resolve_left (by simp)))
  | cons a xs ih =>
    by_cases need : Need f a
    · have keep := ih (fun i => i = a ∨ r i) (by
        intro u v eq
        apply old
        intro i h
        apply eq
        simpa only [List.mem_cons,or_assoc,or_left_comm,or_comm] using h)
      intro u v h
      apply keep
      rintro i (m|e|g)
      · exact h _ (.inl m)
      · subst i; exact h _ (.inl need)
      exact h _ (.inr g)
    apply ih r
    intro u v h
    let m := fun i => if i = a then v i else u i
    have same : f u = f m := by
      apply Classical.byContradiction
      exact fun ne => need ⟨u,m,fun i e => (ite_eq_right e).symm,ne⟩
    refine same.trans (old m v ?_)
    intro i mem
    by_cases e : i = a
    · exact ite_eq_left e
    exact (ite_eq_right e).trans (h i (by simpa [e] using mem))

theorem principal {f : (A → V) → W} (locality : Local f) (r : Grant A) :
    Reads f r ↔ ∀ i, Need f i → r i := by
  refine ⟨necessary,?_⟩
  rintro ok u v eq
  obtain ⟨xs,h⟩ := locality
  exact restrict xs r (f:=f) (fun a b m => h a b fun i z => m i (.inl z))
    u v fun i m => eq i (m.elim (ok i) id)

theorem pair (f : (A → V) → W) (g : (A → V) → Z) (i : A) :
    Need (fun s => (f s,g s)) i ↔ Need f i ∨ Need g i := by
  constructor
  · rintro ⟨u,v,h,diff⟩
    by_cases e : f u = f v
    · exact .inr ⟨u,v,h,fun eq => diff (Prod.ext e eq)⟩
    exact .inl ⟨u,v,h,e⟩
  rintro (⟨u,v,h,d⟩|⟨u,v,h,d⟩)
  · exact ⟨u,v,h,fun e => d (congrArg Prod.fst e)⟩
  exact ⟨u,v,h,fun e => d (congrArg Prod.snd e)⟩

end Koto.MovingNeeds
