import SkiffTrace

namespace Koto.Skiff
variable {E P S : Type} {R : Order E} {A : Permit E} {u v : Mark E} {x : E}

def strict (R : Order E) (x : E) : Mark E := fun y => R x y ∧ ¬R y x

theorem strictCut (R : Order E) (x : E) : Cut R (strict R x) :=
  fun _ _ h t => ⟨R.via h.1 t,fun f => h.2 (R.via t f)⟩

theorem Built.below (h : Built R A v) (c : Cut R u) (w : Sub u v) : Built R A u :=
  realizable.mpr ⟨c,h.small.sub w,fun y t => h.authorized y (w y t)⟩

theorem forced (c : Cut R u) (s : Step R A u v) (n : ¬u x) (h : v x) :
    Sub (Together R x) (Extra u v) :=
  fun _ q => ⟨s.closed h q.1,fun f => n (c f q.2)⟩

theorem finalStep (h : Live R A x) :
    Built R A (strict R x) ∧ Step R A (strict R x) (R x) ∧
      Extra (strict R x) (R x) = Together R x := by
  have e : Extra (strict R x) (R x) = Together R x := by
    funext y
    apply propext
    exact ⟨fun t => ⟨t.1,Classical.byContradiction fun q => t.2 ⟨t.1,q⟩⟩,
      fun t => ⟨t.1,fun q => q.2 t.2⟩⟩
  exact ⟨h.built.below (strictCut _ _) (fun _ t => t.1),
    ⟨fun _ t => t.1,pastCut _ _,h.built.small.sub (fun _ t => t.1),
    e.symm ▸ h.built.authorized x (R.self x)⟩,e⟩

variable (C : Permit S) (loc : E → S)

def First (R : Order E) (x : E) (budget : Mark S) :=
  ∃ u v, Built R (atSites C loc) u ∧ Step R (atSites C loc) u v ∧
    ¬u x ∧ v x ∧ Sub (imageOf loc (Extra u v)) budget

theorem first (budget : Mark S) :
    First C loc R x budget ↔ Live R (atSites C loc) x ∧
      Sub (imageOf loc (Together R x)) budget := by
  constructor
  · rintro ⟨u,v,b,s,n,t,g⟩
    refine ⟨⟨v,.push b s,t⟩,?_⟩
    rintro a ⟨y,h,rfl⟩
    exact g _ ⟨y,forced b.cut s n t y h,rfl⟩
  rintro ⟨h,g⟩
  obtain ⟨b,s,e⟩ := finalStep h
  exact ⟨_,_,b,s,fun t => t.2 (R.self _),R.self _,by rw [e];exact g⟩

def loopAt (a b : P) : Edges P := fun i j => i = b ∧ j = a

variable (R : Order E) (p : P → E) (a b : P)

theorem loopPath {x y} (h : link R p (loopAt a b) x y) :
    R x y ∨ (R x (p b) ∧ R (p a) y) := by
  induction h with
  | stay => exact .inl (R.self _)
  | next t _ ih =>
    rcases t with u|⟨i,j,rfl,rfl,rfl,rfl⟩
    · exact ih.imp (R.via u) (fun g => ⟨R.via u g.1,g.2⟩)
    exact .inr ⟨R.self _,ih.elim id And.right⟩

theorem loopGroup (r : R (p a) (p b)) :
    imageOf loc (Together (link R p (loopAt a b)) (p a)) = span R p loc a b := by
  apply congrArg (imageOf loc)
  funext x
  apply propext
  constructor
  · rintro ⟨u,v⟩
    exact ⟨(loopPath R p a b u).elim id And.right,
      (loopPath R p a b v).elim (fun t => R.via t r) And.left⟩
  rintro ⟨u,v⟩
  exact ⟨retain R p _ u,(link R p _).via (retain R p _ v)
    (edge (.inr ⟨b,a,rfl,rfl,rfl,rfl⟩))⟩

theorem probe (r : R (p a) (p b)) (l : Live R (atSites C loc) (p a)) (w : Mark S) :
    First C loc (link R p (loopAt a b)) (p a) w ↔
      C.ok (span R p loc a b) ∧ Sub (span R p loc a b) w := by
  rw [first,loopGroup loc R p a b r]
  apply and_congr_left
  intro _
  let T := link R p (loopAt a b)
  let A := atSites C loc
  rw [← loopGroup loc R p a b r]
  change Live T A (p a) ↔ A.ok (Together T (p a))
  refine ⟨fun t => t.built.authorized _ (T.self _),fun k => (live _).mpr ⟨?_,?_⟩⟩
  · exact l.built.small.sub fun _ t => (loopPath R p a b t).elim id And.right
  intro y d
  by_cases g : T y (p a)
  · exact A.less (fun _ t => ⟨T.via d t.1,T.via t.2 g⟩) k
  apply A.less _ (l.built.authorized y ((loopPath R p a b d).elim id And.right))
  have back : T (p b) (p a) := edge (.inr ⟨b,a,rfl,rfl,rfl,rfl⟩)
  rintro z ⟨u,v⟩
  exact ⟨(loopPath R p a b u).resolve_right (fun t =>
    g (T.via (retain R p _ t.1) back)),
    (loopPath R p a b v).resolve_right (fun t =>
    g (T.via u (T.via (retain R p _ t.1) back)))⟩

end Koto.Skiff
