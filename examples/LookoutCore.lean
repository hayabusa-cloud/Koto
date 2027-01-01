import Init

/-! A private observation fixes the admissible worlds P. The result f need
only be defined correctly on P. Addresses and replies can be infinite. -/
namespace Koto.Lookout

variable {W I R Y Z : Type} {P B : W → Prop} {a : W → I → R} {f : W → Y}
  {w v : W} {i : I} {xs ys : List I}

def Agree (a : W → I → R) (w v : W) (xs : List I) :=
  ∀ i, i ∈ xs → a w i = a v i

def Cert (P : W → Prop) (a : W → I → R) (f : W → Y) (w : W) (xs : List I) :=
  ∀ v, P v → Agree a w v xs → f w = f v

def Local (P : W → Prop) (a : W → I → R) (f : W → Y) :=
  ∀ w, P w → ∃ xs, Cert P a f w xs

def Need (P : W → Prop) (a : W → I → R) (f : W → Y) (w : W) (i : I) :=
  ∀ xs, Cert P a f w xs → i ∈ xs

theorem Cert.more (h : Cert P a f w xs) (e : xs ⊆ ys) : Cert P a f w ys :=
  fun v pv eq => h v pv fun j m => eq j (e m)

theorem necessary : Need P a f w i ↔
    ∀ xs : List I, i ∉ xs → ∃ v, P v ∧ Agree a w v xs ∧ f w ≠ f v := by
  constructor
  · intro need s n
    apply Classical.byContradiction
    intro h
    refine n (need s ?_)
    intro u p eq
    apply Classical.byContradiction
    intro ne
    exact h ⟨u,p,eq,ne⟩
  · intro h s c
    apply Classical.byContradiction
    intro n
    obtain ⟨u,p,e,d⟩ := h s n
    exact d (c u p e)

/-- The simpler one-address criterion requires a finite cover of the other
observations. Dependence between addresses is allowed. -/
theorem covered (cover : ∀ j, j ≠ i → j ∈ xs) (absent : i ∉ xs) :
    Need P a f w i ↔ ∃ v, P v ∧ (∀ j, j ≠ i → a w j = a v j) ∧ f w ≠ f v := by
  constructor
  · intro h
    obtain ⟨u,p,e,d⟩ := necessary.mp h xs absent
    exact ⟨u,p,fun j n => e j (cover j n),d⟩
  · rintro ⟨u,p,e,d⟩
    exact necessary.mpr fun s n =>
      ⟨u,p,fun j m => e j (fun eq => n (eq ▸ m)),d⟩

/-- An arbitrary supply of fresh names defeats the converse without a cover.
None is the summary bit, some j the indicator for marker j. -/
def marker (w i : Option I) : Prop := match i with
  | none => w ≠ none
  | some j => w = some j

theorem escape (fresh : ∀ xs : List (Option I), ∃ j, some j ∉ xs) :
    Local (fun _ => True) (marker (I:=I)) (fun w => w ≠ none) ∧
    Need (fun _ => True) marker (fun w => w ≠ none) (none : Option I) none ∧
    (∀ v : Option I, (∀ j, marker none (some j) = marker v (some j)) → v = none) := by
  refine ⟨fun u _ => ⟨[none], fun _ _ e => e none (by simp)⟩,necessary.mpr ?_,?_⟩
  · intro s n
    obtain ⟨j,m⟩ := fresh s
    refine ⟨some j,trivial,?_,by simp⟩
    rintro (_|k) t
    · exact (n t).elim
    · have d : j ≠ k := fun h => m (h.symm ▸ t)
      simp [marker,d]
  · rintro (_|j) h
    · rfl
    · simpa [marker] using h j

def Varies (B : W → Prop) (f : W → Y) :=
  ∃ w v, B w ∧ B v ∧ f w ≠ f v

def Split (P : W → Prop) (a : W → I → R) (f : W → Y) (B : W → Prop) (i : I) :=
  (∀ w, B w → Need P a f w i) ∧ Varies B (fun w => a w i)

def Separable (P : W → Prop) (a : W → I → R) (f : W → Y) :=
  ∀ B : W → Prop, (∀ w, B w → P w) → Varies B f → ∃ i, Split P a f B i

def Test (P : W → Prop) (a : W → I → R) (f : W → Y) :=
  ∀ us : List W, (∀ w, w ∈ us → P w) → Varies (· ∈ us) f → ∃ i, Split P a f (· ∈ us) i

theorem Separable.test (s : Separable P a f) : Test P a f :=
  fun us => s (· ∈ us)

/-- Every failure has a short concrete obstruction. Start with two
distinguishable worlds. For each address of just one certificate, keep at
most one world which can dispense with that address. -/
theorem obstruction (bw : B w) (bv : B v) (d : f w ≠ f v)
    (c : Cert P a f w xs) (fail : ¬ ∃ i, Split P a f B i) :
    ∃ us : List W, us.length = xs.length + 2 ∧ (∀ u, u ∈ us → B u) ∧
      Varies (· ∈ us) f ∧ ¬ ∃ i, Split P a f (· ∈ us) i := by
  classical
  have block (i : I) : ∃ u, B u ∧ (Varies B (fun t => a t i) → ¬ Need P a f u i) := by
    by_cases h : Varies B (fun t => a t i)
    · apply Classical.byContradiction
      intro b
      exact fail ⟨i,fun u bu => Classical.byContradiction fun n =>
        b ⟨u,bu,fun _ => n⟩,h⟩
    · exact ⟨w,bw,fun t => (h t).elim⟩
  let g i := (block i).choose
  let us := w :: v :: xs.map g
  have sub : ∀ u, u ∈ us → B u := by
    intro u m
    simp [us] at m
    rcases m with rfl | rfl | ⟨j,_,rfl⟩
    · exact bw
    · exact bv
    · exact (block j).choose_spec.1
  have mw : w ∈ us := by simp [us]
  refine ⟨us,by simp [us],sub,⟨w,v,mw,by simp [us],d⟩,?_⟩
  rintro ⟨i,n,x,y,h,k,ne⟩
  have m := n w mw xs c
  have mg : g i ∈ us := List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨i,m,rfl⟩))
  exact (block i).choose_spec.2 ⟨x,y,sub x h,sub y k,ne⟩ (n _ mg)

theorem Test.lift (s : Test P a f) (l : Local P a f) : Separable P a f := by
  rintro B sub ⟨u,v,bu,bv,d⟩
  apply Classical.byContradiction
  intro fail
  obtain ⟨xs,c⟩ := l u (sub _ bu)
  obtain ⟨us,_,b,d,h⟩ := obstruction bu bv d c fail
  exact h (s us (fun t m => sub _ (b _ m)) d)

end Koto.Lookout
