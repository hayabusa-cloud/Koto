import SkiffCompare

namespace Koto.Skiff
variable {E F P S : Type}

structure Component (E P S : Type) where
  base : Order E
  pin : P → E
  sep : Separate pin
  place : E → S

namespace Component
variable (C : Permit S) (M : Component E P S) (N : Component F P S)

abbrev info := see C M.base M.pin M.place
abbrev play (h : Edges P) := Plays (link M.base M.pin h) (atSites C M.place) M.pin
abbrev starts (h : Edges P) (a : P) :=
  First C M.place (link M.base M.pin h) (M.pin a)

theorem start (h : Edges P) (a : P) (w : Mark S) :
    M.starts C h a w ↔ (revise C (M.info C) h).live a ∧
      Sub ((revise C (M.info C) h).middle a a) w := by
  rw [← compose C M.base M.pin M.place h M.sep]
  exact first _ _ _

def Includes :=
  (∀ h u, M.play C h u → N.play C h u) ∧
  ∀ h a w, M.starts C h a w → N.starts C h a w

theorem sound (s : Sim C (M.info C) (N.info C)) : Includes C M N := by
  have k := supported C N.base N.pin N.place
  constructor
  · intro h u g
    have a := (client M.sep h u).mp g
    exact (client N.sep h u).mpr fun n => ⟨s.shows k h (a n).1,(a n).2⟩
  intro h a w u
  obtain ⟨l,g⟩ := (M.start C h a w).mp u
  have x := s.extend k h a l
  exact (N.start C h a w).mpr ⟨x.1,fun _ m => g _ (x.2.2 _ m)⟩

def blank : Edges P := fun _ _ => False

theorem detached : link M.base M.pin blank = M.base := by
  apply Order.ext
  intro x y
  refine ⟨fun t => ?_,retain _ _ _⟩
  induction t with
  | stay => exact M.base.self _
  | next d _ ih =>
    rcases d with a|⟨_,_,_,_,f⟩
    · exact M.base.via a ih
    exact False.elim f

/-- Only constant checkpoints without a client and first steps after
adding at most one edge are needed for arbitrary clients and streams. -/
def Tests :=
  (∀ u, M.play C blank (fun _ => u) → N.play C blank (fun _ => u)) ∧
  ∀ a b w, M.starts C (loopAt a b) a w → N.starts C (loopAt a b) a w

theorem complete (s : Tests C M N) : Sim C (M.info C) (N.info C) := by
  have row : ∀ i, (M.info C).live i → (N.info C).live i ∧
      Sub ((N.info C).prior i) ((M.info C).prior i) := by
    intro i l
    let u := (M.info C).prior i
    have b : M.play C blank (fun _ => u) := by
      unfold play
      rw [M.detached]
      exact ⟨fun _ => M.base (M.pin i),l.built,fun _ => ⟨.stop _,fun _ => Iff.rfl⟩⟩
    have f := s.1 u b
    unfold play at f
    rw [N.detached] at f
    obtain ⟨_,t,g⟩ := f
    have h := visible N.sep t (g 0).2
    have r : u i := M.base.self _
    exact ⟨h.2.2 _ r,fun _ q => h.1 r q⟩
  refine ⟨fun i l => (row i l).1,fun i j l => (row i l).2 j,?_⟩
  intro i j l v grant
  have src := (probe C M.place M.base M.pin i j ((row i l).2 j v) l
    ((M.info C).middle i j)).mpr ⟨grant,fun _ t => t⟩
  exact ((probe C N.place N.base N.pin i j v (row i l).1 _).mp (s.2 i j _ src)).2

theorem full : Includes C M N ↔ Sim C (M.info C) (N.info C) :=
  ⟨fun k => complete C M N ⟨fun _ => k.1 _ _,fun _ _ _ => k.2 _ _ _⟩,sound C M N⟩

theorem basis : Includes C M N ↔ Tests C M N :=
  ⟨fun k => ⟨fun _ => k.1 _ _,fun _ _ _ => k.2 _ _ _⟩,
   fun t => sound C M N (complete C M N t)⟩

end Component
end Koto.Skiff
