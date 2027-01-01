import PrismWindow

/-! For a fixed user result, a single finite observation can characterize
its entire fiber. The proof uses two local certificates at derived extrema. -/
namespace Koto.Prism

open Lookout

variable {E Y Z : Type} {p : Order E} {w v u : World E} {i j : E}
    {f : World E → Y} {xs : List E}

def Cell (p : Order E) (f : World E → Y) (w : World E) :=
  fun u => p.Cut u ∧ f u = f w

def Uniform (p : Order E) (f : World E → Y) (w : World E) :=
  ∃ xs, ∀ v, p.Cut v → (f v = f w ↔ Agree id w v xs)

theorem validCell (p : Order E) (f : World E → Y) (w : World E) : InCuts p (Cell p f w) :=
  fun _ t => t.1

theorem separate (l : Local p.Cut id f) (w : World E) : Separated p (Cell p f w) := by
  intro u c all
  obtain ⟨s,t⟩ := l u c
  obtain ⟨v,b,e⟩ := all s
  exact ⟨c,(t v b.1 e).trans b.2⟩

theorem boxEnds (c : p.Cut w) (h : Box p (Cell p f w)) :
    Cell p f w (low (Cell p f w)) ∧ Cell p f w (high (Cell p f w)) := by
  have sub : low (Cell p f w) ⊑ₚ high (Cell p f w) :=
    fun _ e => ⟨w,⟨c,rfl⟩,e _ ⟨c,rfl⟩⟩
  have ends := (validCell p f w).ends
  exact ⟨h _ ends.1 (fun _ x => x) sub,h _ ends.2 sub (fun _ x => x)⟩

theorem compileCell (l : Local p.Cut id f) (c : p.Cut w) (h : Box p (Cell p f w)) :
    Uniform p f w := by
  classical
  let F := Cell p f w
  obtain ⟨b,t⟩ := boxEnds c h
  obtain ⟨s,a⟩ := l _ b.1
  obtain ⟨r,d⟩ := l _ t.1
  let pos := s.filter fun i => decide (low F i)
  let neg := r.filter fun i => decide (¬ high F i)
  refine ⟨pos++neg,?_⟩
  intro v cv
  constructor
  · intro eq i m
    change w i = v i
    rcases List.mem_append.mp m with e|e
    · have x := of_decide_eq_true (List.mem_filter.mp e).2
      exact propext ⟨fun _ => x _ ⟨cv,eq⟩,fun _ => x _ ⟨c,rfl⟩⟩
    · have x := of_decide_eq_true (List.mem_filter.mp e).2
      exact propext ⟨fun m => (x ⟨w,⟨c,rfl⟩,m⟩).elim,fun m => (x ⟨v,⟨cv,eq⟩,m⟩).elim⟩
  · intro agree
    have m : F (meet (low F) v) := by
      refine ⟨b.1.meet cv,(a _ (b.1.meet cv) ?_).symm.trans b.2⟩
      intro i e
      refine propext ⟨fun x => ⟨x,?_⟩,And.left⟩
      have eq := agree i (List.mem_append_left _ (List.mem_filter.mpr ⟨e,decide_eq_true x⟩))
      exact Eq.mp eq (x _ ⟨c,rfl⟩)
    have n : F (join (high F) v) := by
      refine ⟨t.1.join cv,(d _ (t.1.join cv) ?_).symm.trans t.2⟩
      intro i e
      refine propext ⟨Or.inl,?_⟩
      rintro (x|x)
      · exact x
      apply Classical.byContradiction
      intro no
      have eq := agree i (List.mem_append_right _ (List.mem_filter.mpr ⟨e,decide_eq_true no⟩))
      exact no ⟨w,⟨c,rfl⟩,Eq.mpr eq x⟩
    exact (h v cv (fun _ x => (x _ m).2) (fun _ x => ⟨_,n,.inr x⟩)).2

theorem Uniform.box (h : Uniform p f w) : Box p (Cell p f w) := by
  obtain ⟨s,e⟩ := h
  intro v cv b t
  refine ⟨cv,(e v cv).mpr ?_⟩
  intro i m
  refine propext ⟨fun x => b i ?_,?_⟩
  · intro u h
    exact Eq.mp ((e _ h.1).mp h.2 i m) x
  · intro x
    obtain ⟨u,h,k⟩ := t i x
    exact Eq.mpr ((e _ h.1).mp h.2 i m) k

theorem receipt (l : Local p.Cut id f) (c : p.Cut w) :
    (PairTest p (Cell p f w) ↔ Uniform p f w) ∧
    (Uniform p f w ↔ Regular (Cell p f w) ∧ Convex p (Cell p f w)) := by
  have e := classify (validCell p f w) (separate l w) (show Cell p f w w from ⟨c,rfl⟩)
  have r : Box p (Cell p f w) ↔ Uniform p f w := ⟨compileCell l c,Uniform.box⟩
  exact ⟨e.1.trans r,r.symm.trans e.2⟩

/-- Observing the whole query path and replies distinguishes no two
worlds with the same answer. The strategy is fixed for the comparison. -/
def Transparent (p : Order E) (f : World E → Y) (m : Machine E Prop Y) :=
  ∀ w v, p.Cut w → p.Cut v → f w = f v → ∀ xs ys,
    Run m w m.start xs (f w) → Run m v m.start ys (f v) →
      xs = ys ∧ Agree id w v xs

theorem transparent {m : Machine E Prop Y} (best : Best p.Cut id f m) :
    Transparent p f m ↔ ∀ w, p.Cut w → PairTest p (Cell p f w) := by
  constructor
  · intro h x a
    apply (receipt best.1.localInfo a).1.mpr
    obtain ⟨s,r⟩ := best.1 x a
    refine ⟨s,?_⟩
    intro y b
    obtain ⟨t,z⟩ := best.1 y b
    exact ⟨fun e => (h x y a b e.symm s t r z).2,fun eq => (r.cert best.1 y b eq).symm⟩
  · intro all x y a b d s t r z
    obtain ⟨q,h⟩ := (receipt best.1.localInfo a).1.mp (all _ a)
    have cert : Cert p.Cut id f x q := fun u k e => ((h u k).mpr e).symm
    have e : Agree id x y s := fun i m =>
      (h y b).mp d.symm i (((footprint best a r).2 i).mp m q cert)
    exact ⟨(Run.replay (a:=id) (w:=x) (v:=y) r z e).1,e⟩

end Koto.Prism
