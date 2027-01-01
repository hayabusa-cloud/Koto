import SkiffLink

namespace Koto.Skiff
variable {E P S : Type}

def Separate (p : P → E) := ∀ ⦃x y⦄, p x = p y → x = y

theorem Small.pre {p : P → E} (inj : Separate p) (a : P) {u : Mark E} (fin : Small u) :
    Small (fun i => u (p i)) := by
  classical
  obtain ⟨l,c⟩ := fin
  let inv := fun e => if h : ∃ i, p i = e then h.choose else a
  refine ⟨l.map inv,fun i t => List.mem_map.mpr ⟨p i,c _ t,?_⟩⟩
  have h : ∃ j, p j = p i := ⟨i,rfl⟩
  simp only [inv,dite_eq_left h]
  exact inj h.choose_spec

theorem Live.weaken {R T : Order E} {x} {C : Permit E}
    (a : Live T C x) (w : ∀ ⦃i j⦄, R i j → T i j) : Live R C x := by
  obtain ⟨f,g⟩ := (live _).mp a
  exact (live _).mpr ⟨f.sub (fun _ t => w t),
    fun y t => C.less (fun _ z => ⟨w z.1,w z.2⟩) (g y (w t))⟩

structure Summary (P S : Type) where
  prior : Order P
  live : Mark P
  middle : P → P → Mark S

variable (C : Permit S) (R : Order E) (p : P → E) (loc : E → S) (h : Edges P)

def see : Summary P S :=
  ⟨project R p,fun a => Live R (atSites C loc) (p a),span R p loc⟩

def revise (C : Permit S) (z : Summary P S) (h : Edges P) : Summary P S :=
  let D := augment z.prior h
  let m := expandSpan D z.middle
  ⟨D,fun a => Small (D a) ∧ ∀ b, D a b → z.live b ∧ C.ok (m b b),m⟩

theorem exitPast {a y} (t : link R p h (p a) y) :
    ∃ b, front R p h a b ∧ R (p b) y := by
  rcases splitPath R p h t with u|⟨i,j,u,v,w⟩
  · exact ⟨a,.stay _,u⟩
  exact ⟨j,.next (.inl u) v,w⟩

theorem hiddenCycle {y} (no : ¬∃ c, Together (link R p h) y (p c)) :
    Sub (Together (link R p h) y) (Together R y) := by
  rintro z ⟨l,r⟩
  rcases splitPath R p h l with u|⟨i,j,t,v,w⟩
  · rcases splitPath R p h r with g|⟨i,j,t,v,w⟩
    · exact ⟨u,g⟩
    exact False.elim (no ⟨j,(link R p h).via l
      ((link R p h).via (retain R p h t) (lift R p h v)),retain R p h w⟩)
  exact False.elim (no ⟨j,(link R p h).via (retain R p h t) (lift R p h v),
    (link R p h).via (retain R p h w) r⟩)

theorem updated (inj : Separate p) (a : P) :
    Live (link R p h) (atSites C loc) (p a) ↔ (revise C (see C R p loc) h).live a := by
  let T := link R p h
  let A := atSites C loc
  change Live T A (p a) ↔ Small (front R p h a) ∧
    ∀ b, front R p h a b → Live R A (p b) ∧ C.ok (expandSpan (front R p h) (span R p loc) b b)
  simp only [← interval R p h loc]
  constructor
  · intro t
    refine ⟨(Small.pre inj a t.built.small).sub (fun _ => lift R p h),?_⟩
    intro b u
    have q := t.past (lift R p h u)
    exact ⟨q.weaken (fun _ _ => retain R p h),(live _).mp q |>.2 _ (T.self _)⟩
  rintro ⟨f,g⟩
  refine (live _).mpr ⟨?_,?_⟩
  · exact (Small.family (s := fun b => R (p b)) f
      (fun b d => (g b d).1.built.small)).sub (fun _ => exitPast R p h)
  intro y d
  by_cases t : ∃ c, Together T y (p c)
  · obtain ⟨c,u,v⟩ := t
    have b := (publicPath R p h).mp (T.via d u)
    have j : A.ok (Together T (p c)) := (g c b).2
    exact A.less (fun _ t => ⟨T.via v t.1,T.via t.2 u⟩) j
  obtain ⟨b,u,v⟩ := exitPast R p h d
  exact A.less (hiddenCycle R p h t) (((live _).mp (g b u).1).2 y v)

theorem Order.ext {D H : Order E} (e : ∀ i j, D i j ↔ H i j) : D = H := by
  have a : D.dep = H.dep := funext fun i => funext fun j => propext (e i j)
  cases D
  cases H
  cases a
  rfl

theorem Summary.ext {x y : Summary P S} (d : x.prior = y.prior)
    (l : x.live = y.live) (s : x.middle = y.middle) : x = y := by
  cases x
  cases y
  simp_all

/-- Hide before or after imposing the client's new prerequisites. -/
theorem compose (inj : Separate p) :
    see C (link R p h) p loc = revise C (see C R p loc) h :=
  Summary.ext (Order.ext fun _ _ => publicPath R p h)
    (funext fun a => propext (updated C R p loc h inj a))
    (funext fun a => funext (interval R p h loc a))

end Koto.Skiff
