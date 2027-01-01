import WeftProtocol

namespace Koto.Weft

variable {S E W : Type} {p : Plant S E W} {A B : Calendar E}
    {R d : Demand S W}

/-- R proposes pairs that remain indistinguishable at each observation.
One scheduled send refutes R if it can expose such a pair even when
the sender must still identify every pair claimed at the source. -/
def attacks (p : Plant S E W) (R : Demand S W) : Calendar E :=
  fun e s => ∃ t x y, s + p.delay e ≤ t ∧ R (p.dst e) t x y ∧
    ¬ Telltale.Joined (R (p.src e) s) (p.guard e) x y

def compatible (p : Plant S E W) (R : Demand S W) :=
  ∀ i t x y, R i t x y → p.seen i t x y

def bad (p : Plant S E W) (d R : Demand S W) :=
  compatible p R ∧ ∃ i t x y, R i t x y ∧ ¬ d i t x y

def hit (A B : Calendar E) := ∃ e s, A e s ∧ B e s

theorem avoids (p : Plant S E W) (A : Calendar E) :
    ¬ hit A (attacks p (blind p A)) := by
  rintro ⟨e,s,a,t,x,y,c,h,k⟩
  exact k (Telltale.row.mp ((same_best.mpr h).2 e s a rfl c))

theorem greatest (c : compatible p R) (z : ¬ hit A (attacks p R)) :
    ∀ i t x y, R i t x y → blind p A i t x y := by
  intro i t x y h k
  induction k with
  | read k => exact k (c _ _ _ _ h)
  | @route i t x y e s f a b l g u _ ih =>
    subst i
    exact z ⟨e,s,a,t,x,y,l,h,fun r => u (r.respects
      (fun v w k => Classical.byContradiction fun n => ih v w n k) g)⟩

/-- The rejected candidate itself supplies the next necessary constraint. -/
theorem separate (z : ¬ Possible p A d) : bad p d (blind p A) := by
  refine ⟨fun _ _ _ _ h => (same_best.mpr h).1,?_⟩
  apply Classical.byContradiction
  intro k
  exact z (handles_best.mpr fun i t x y l =>
    Classical.byContradiction fun n => k ⟨i,t,x,y,same_best.mp l,n⟩)

theorem transversal : Possible p A d ↔ ∀ r, bad p d r → hit A (attacks p r) := by
  constructor
  · rintro h r ⟨c,i,t,x,y,l,k⟩
    exact Classical.byContradiction fun z => greatest c z i t x y l (criterion.mp h i t x y k)
  intro h
  exact Classical.byContradiction fun z => avoids p A (h _ (separate z))

theorem obstruction_union {J : Type} {ds : J → Demand S W} :
    bad p (together ds) R ↔ ∃ j, bad p (ds j) R := by
  constructor
  · rintro ⟨c,i,t,x,y,h,k⟩
    exact Classical.byContradiction fun n =>
      k fun j => Classical.byContradiction fun u => n ⟨j,c,i,t,x,y,h,u⟩
  rintro ⟨j,c,i,t,x,y,h,k⟩
  exact ⟨c,i,t,x,y,h,fun g => k (g j)⟩

/-- Any context may add links, even with no bound on their number.
Only the unhit obstructions cross this interface. -/
def residual (p : Plant S E W) (d : Demand S W) (A : Calendar E) :=
  fun r => bad p d r ∧ ¬ hit A (attacks p r)

theorem plug : Possible p (fun e s => A e s ∨ B e s) d ↔
    ∀ r, residual p d A r → hit B (attacks p r) := by
  rw [transversal]
  constructor
  · rintro h r ⟨z,n⟩
    obtain ⟨e,s,a|b,k⟩ := h r z
    · exact False.elim (n ⟨e,s,a,k⟩)
    exact ⟨e,s,b,k⟩
  intro h r z
  by_cases e : hit A (attacks p r)
  · obtain ⟨i,t,l,k⟩ := e
    exact ⟨i,t,.inl l,k⟩
  obtain ⟨i,t,l,k⟩ := h r ⟨z,e⟩
  exact ⟨i,t,.inr l,k⟩

end Koto.Weft
