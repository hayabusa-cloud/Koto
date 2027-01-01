import LookoutPlace

/-! Fresh prices on every named event, including prerequisites.
The domain contains all ideals of a preorder, including infinite ones. -/
namespace Koto.Prism
open Lookout

abbrev World (E : Type) := E → Prop

structure Order (E : Type) where
  rel : E → E → Prop
  refl : ∀ i, rel i i
  trans : ∀ {i j k}, rel i j → rel j k → rel i k

variable {E Y Z : Type} {p : Order E} {w v u : World E} {i j : E}
    {f : World E → Y} {xs : List E}

def Order.Cut (p : Order E) (w : World E) :=
  ∀ ⦃i j⦄, p.rel i j → w j → w i

def Below (u v : World E) := ∀ i, u i → v i
infix:50 " ⊑ₚ " => Below

def meet (w v : World E) : World E := fun i => w i ∧ v i
def join (w v : World E) : World E := fun i => w i ∨ v i

theorem Order.Cut.meet (a : p.Cut w) (b : p.Cut v) : p.Cut (meet w v) :=
  fun _ _ r t => ⟨a r t.1,b r t.2⟩

theorem Order.Cut.join (a : p.Cut w) (b : p.Cut v) : p.Cut (join w v) :=
  fun _ _ r t => t.imp (a r) (b r)

def Order.Free (p : Order E) (i : E) :=
  ∀ j, p.rel i j ∨ p.rel j i → j = i

theorem link (r : p.rel i j) (ne : i ≠ j) : ¬ p.Free i ∧ ¬ p.Free j :=
  ⟨fun h => ne (h _ (.inl r)).symm, fun h => ne (h _ (.inr r))⟩

def fill (p : Order E) (w : World E) (b : Prop) : World E :=
  fun i => (p.Free i ∧ w i) ∨ (¬ p.Free i ∧ b)

theorem fillCut (p : Order E) (w : World E) (b : Prop) : p.Cut (fill p w b) := by
  intro i j r h
  by_cases eq : i = j
  · exact eq.symm ▸ h
  obtain ⟨l,t⟩ := link r eq
  exact .inr ⟨l,(h.resolve_left (fun m => t m.1)).2⟩

theorem fillFree (h : p.Free i) (w : World E) (b : Prop) : fill p w b i = w i := by
  simp [fill,h]

/-- If a single other observation settles i at this input then no least
reader queries i here. The alternative certificate can add j. -/
theorem avoid (l : Local p.Cut id f) (a : p.Cut w) (ne : i ≠ j)
    (implies : ∀ v, p.Cut v → w j = v j → w i = v i) : ¬ Need p.Cut id f w i := by
  classical
  intro n
  obtain ⟨s,c⟩ := l w a
  obtain ⟨v,b,e,d⟩ := necessary.mp n (j::s.filter (· != i)) (by simp [ne])
  apply d
  apply c v b
  intro k m
  by_cases eq : k = i
  · subst k
    exact implies v b (e j (by simp))
  · exact e _ (by simp [m,eq])

/-- Two extensions of any assignment to the isolated fields suffice to
exclude every incident field as a common split of that fiber. -/
theorem isolated (l : Local p.Cut id f)
    (lo : Need p.Cut id f (fill p w False) i)
    (hi : Need p.Cut id f (fill p w True) i) : p.Free i := by
  intro j r
  apply Classical.byContradiction
  intro ne
  rcases r with h|h
  · obtain ⟨x,y⟩ := link h (Ne.symm ne)
    refine avoid l (fillCut p w True) (Ne.symm ne) ?_ hi
    intro v b e
    have t : v j := e ▸ (show fill p w True j from .inr ⟨y,trivial⟩)
    exact propext ⟨fun _ => b h t,fun _ => .inr ⟨x,trivial⟩⟩
  · obtain ⟨x,y⟩ := link h ne
    refine avoid l (fillCut p w False) (Ne.symm ne) ?_ lo
    intro v b e
    have t : ¬ v j := by rw [← e]; simp [fill,x]
    have s : ¬ v i := fun a => t (b h a)
    simp [fill,y,s]

def Factors (p : Order E) (f : World E → Y) :=
  ∀ w v, p.Cut w → p.Cut v → (∀ i, p.Free i → w i = v i) → f w = f v

theorem rigidity (d : Derivable p.Cut id f) : Factors p f := by
  intro x y a b agree
  apply Classical.byContradiction
  intro diff
  let B (u : World E) := p.Cut u ∧ ∀ i, p.Free i → x i = u i
  have all (flag : Prop) : B (fill p x flag) :=
    ⟨fillCut ..,fun _ e => (fillFree e _ _).symm⟩
  obtain ⟨i,n,v,w,h,k,ne⟩ := d.2 B (fun _ t => t.1)
    ⟨x,y,⟨a,fun _ _ => rfl⟩,⟨b,agree⟩,diff⟩
  have free := isolated d.1 (n _ (all False)) (n _ (all True))
  exact ne ((h.2 i free).symm.trans (k.2 i free))

theorem unused (d : Derivable p.Cut id f) (a : p.Cut w) (n : Need p.Cut id f w i) :
    p.Free i := by
  classical
  apply Classical.byContradiction
  intro no
  obtain ⟨s,c⟩ := d.1 _ a
  obtain ⟨v,b,e,ne⟩ := necessary.mp n (s.filter (fun j => j != i)) (by simp)
  let z : World E := fun j => if p.Free j then v j else w j
  have valid : p.Cut z := by
    intro j k r h
    by_cases eq : j = k
    · exact eq.symm ▸ h
    obtain ⟨x,y⟩ := link r eq
    simp only [z,y,↓reduceIte] at h
    simpa only [z,x,↓reduceIte] using a r h
  refine ne ((c z valid ?_).trans (rigidity d z v valid b (fun j h => by simp [z,h])))
  intro j m
  by_cases t : p.Free j
  · have neq : j ≠ i := fun eq => no (eq ▸ t)
    simpa [z,t] using e j (by simp [m,neq])
  · simp [z,t]

end Koto.Prism
