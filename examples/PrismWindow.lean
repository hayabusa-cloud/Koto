import PrismSchedule

/-! What information can a receipt omit while remaining checkable against
every finite collection of independently observed events? -/
namespace Koto.Prism

open Lookout

variable {E Y Z : Type} {p : Order E} {w v u : World E} {i j : E}
    {f : World E → Y} {xs : List E}

variable {F G : World E → Prop}

def low (F : World E → Prop) : World E := fun i => ∀ w, F w → w i
def high (F : World E → Prop) : World E := fun i => ∃ w, F w ∧ w i

def InCuts (p : Order E) (F : World E → Prop) := ∀ w, F w → p.Cut w
def Box (p : Order E) (F : World E → Prop) :=
  ∀ u, p.Cut u → low F ⊑ₚ u → u ⊑ₚ high F → F u

def Convex (p : Order E) (F : World E → Prop) :=
  ∀ u v w, F u → F v → p.Cut w → u ⊑ₚ w → w ⊑ₚ v → F w

def Regular (F : World E → Prop) :=
  ∀ u v, F u → F v → F (meet u v) ∧ F (join u v)

/-- Every cut outside F can be separated from F on finitely many fields. -/
def Separated (p : Order E) (F : World E → Prop) :=
  ∀ w, p.Cut w → (∀ xs, ∃ v, F v ∧ Agree id w v xs) → F w

def PairTest (p : Order E) (F : World E → Prop) :=
  ∀ w, p.Cut w → ∀ xs : List E, (∀ i, i ∈ xs → ∃ v, F v ∧ w i = v i) →
    ∃ u, F u ∧ Agree id w u xs

theorem inside (h : F w) : low F ⊑ₚ w ∧ w ⊑ₚ high F :=
  ⟨fun _ t => t _ h,fun _ t => ⟨_,h,t⟩⟩

theorem InCuts.ends (h : InCuts p F) : p.Cut (low F) ∧ p.Cut (high F) := by
  refine ⟨fun _ _ r t w b => h _ b r (t w b),?_⟩
  rintro _ _ r ⟨u,b,m⟩
  exact ⟨u,b,h _ b r m⟩

theorem Box.restrict (box : Box p F) (cut : InCuts p F) :
    Regular F ∧ Convex p F := by
  constructor
  · intro x y h k
    exact ⟨box _ ((cut _ h).meet (cut _ k))
      (fun i b => ⟨b _ h,b _ k⟩) (fun i b => ⟨x,h,b.1⟩),
      box _ ((cut _ h).join (cut _ k)) (fun _ b => .inl (b _ h))
        (fun i b => b.elim (fun e => ⟨x,h,e⟩) (fun e => ⟨y,k,e⟩))⟩
  · intro x y z h k c a b
    exact box _ c (fun i e => a i (e _ h)) (fun i e => ⟨y,k,b i e⟩)

/-- Clamp any consistent partial record into the interval. -/
theorem Box.test (box : Box p F) (cut : InCuts p F) (b : F u) : PairTest p F := by
  intro x cx s localOK
  let y := join (low F) (meet x (high F))
  have h : F y := box _ (cut.ends.1.join (cx.meet cut.ends.2)) (fun _ e => .inl e)
    (fun _ e => e.elim (fun e => ⟨u,b,e _ b⟩) And.right)
  refine ⟨y,h,?_⟩
  intro i m
  obtain ⟨v,k,eq⟩ := localOK i m
  change x i = y i
  exact propext ⟨fun t => .inr ⟨t,v,k,eq ▸ t⟩,
    fun t => t.elim (fun e => eq.symm ▸ e _ k) And.left⟩

theorem PairTest.box (t : PairTest p F) (s : Separated p F) : Box p F := by
  intro x c l h
  apply s _ c
  intro xs
  apply t _ c xs
  intro i _
  by_cases e : x i
  · obtain ⟨v,k,b⟩ := h i e
    exact ⟨v,k,propext ⟨fun _ => b,fun _ => e⟩⟩
  · apply Classical.byContradiction
    intro n
    refine e (l i ?_)
    intro v k
    exact Classical.byContradiction fun b => n ⟨v,k,propext ⟨fun a => (e a).elim,fun a => (b a).elim⟩⟩

theorem Regular.ends (reg : Regular F) (cut : InCuts p F) (sep : Separated p F) (h : F w) :
    F (low F) ∧ F (high F) := by
  constructor
  · apply sep _ cut.ends.1
    intro s
    induction s with
    | nil => exact ⟨w,h,by simp [Agree]⟩
    | cons i s ih =>
      obtain ⟨u,b,e⟩ := ih
      have choose : ∃ v, F v ∧ (v i → low F i) := by
        apply Classical.byContradiction
        intro no
        have t : low F i := fun v k => Classical.byContradiction fun n =>
          no ⟨v,k,fun a => (n a).elim⟩
        exact no ⟨w,h,fun _ => t⟩
      obtain ⟨v,k,sat⟩ := choose
      refine ⟨_,(reg _ _ b k).1,?_⟩
      intro j m
      change low F j = meet u v j
      refine propext ⟨fun t => ⟨t _ b,t _ k⟩,?_⟩
      intro t
      rcases List.mem_cons.mp m with rfl | d
      · exact sat t.2
      · exact Eq.mpr (e j d) t.1
  · apply sep _ cut.ends.2
    intro s
    induction s with
    | nil => exact ⟨w,h,by simp [Agree]⟩
    | cons i s ih =>
      obtain ⟨u,b,e⟩ := ih
      have choose : ∃ v, F v ∧ (high F i → v i) := by
        by_cases m : high F i
        · obtain ⟨v,k,x⟩ := m
          exact ⟨v,k,fun _ => x⟩
        · exact ⟨w,h,fun t => (m t).elim⟩
      obtain ⟨v,k,sat⟩ := choose
      refine ⟨_,(reg _ _ b k).2,?_⟩
      intro j m
      change high F j = join u v j
      refine propext ⟨?_,fun t => t.elim (fun a => ⟨u,b,a⟩) (fun a => ⟨v,k,a⟩)⟩
      intro t
      rcases List.mem_cons.mp m with rfl | d
      · exact .inr (sat t)
      · exact .inl (Eq.mp (e j d) t)

theorem classify (cut : InCuts p F) (sep : Separated p F) (nonempty : F w) :
    (PairTest p F ↔ Box p F) ∧ (Box p F ↔ Regular F ∧ Convex p F) := by
  refine ⟨⟨fun t => t.box sep,fun b => b.test cut nonempty⟩,⟨fun b => b.restrict cut,?_⟩⟩
  rintro ⟨reg,conv⟩ u c l h
  obtain ⟨a,b⟩ := reg.ends cut sep nonempty
  exact conv _ _ _ a b c l h

/-- Pairwise compatibility is complete for arbitrary families of boxes.
A joint witness is the join of all the lower endpoints. -/
theorem glue {T : Type} (part : T → World E → Prop)
    (valid : ∀ t, InCuts p (part t)) (boxes : ∀ t, Box p (part t)) :
    (∃ w, p.Cut w ∧ ∀ t, part t w) ↔
      ∀ s t, ∃ w, part s w ∧ part t w := by
  constructor
  · rintro ⟨w,_,h⟩ s t
    exact ⟨w,h s,h t⟩
  intro h
  let x : World E := fun i => ∃ t, low (part t) i
  have c : p.Cut x := by
    rintro i j r ⟨t,b⟩
    exact ⟨t,(valid t).ends.1 r b⟩
  refine ⟨x,c,?_⟩
  intro t
  apply boxes t x c (fun _ e => ⟨t,e⟩)
  rintro i ⟨s,b⟩
  obtain ⟨u,m,n⟩ := h s t
  exact ⟨u,n,b u m⟩

end Koto.Prism
