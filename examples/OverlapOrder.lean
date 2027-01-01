import Init

/-! A local enabling decision over an arbitrary partial order. A cut is
an ideal, including infinite ideals. The observation can be strictly
smaller than the past. Concurrent clients cannot undo positive facts. -/
namespace Koto.OverlapOrder

structure Order (E : Type) where
  prior : E → E → Prop
  irrefl : ∀ x, ¬prior x x
  trans : ∀ {x y z}, prior x y → prior y z → prior x z

variable {E A : Type} (p : Order E)
abbrev Cut (E : Type) := E → Prop

def Ideal (d : Cut E) := ∀ x y, p.prior x y → d y → d x
def Enabled (d : Cut E) (e : E) := ¬d e ∧ ∀ x, p.prior x e → d x
def View (r d : Cut E) := fun x => r x ∧ d x

def Realizes (r : Cut E) (e : E) :=
  ∃ decide : Cut E → Prop, ∀ d, Ideal p d → (decide (View r d) ↔ Enabled p d e)

def Reaches (r : Cut E) (e x : E) :=
  ∃ y, r y ∧ p.prior y e ∧ (x = y ∨ p.prior x y)

def Enough (r : Cut E) (e : E) :=
  r e ∧ ∀ x, p.prior x e → Reaches p r e x

theorem past (e : E) : Ideal p (fun x => p.prior x e) :=
  fun _ _ xy ye => p.trans xy ye

theorem mustSee {r : Cut E} {e} (h : Realizes p r e) : Enough p r e := by
  obtain ⟨dec,ok⟩ := h
  let base := fun x => p.prior x e
  have ready := (ok base (past p e)).mpr ⟨p.irrefl e,fun _ hx => hx⟩
  constructor
  · apply Classical.byContradiction
    intro miss
    let add := fun x => x = e ∨ base x
    have closed : Ideal p add := by
      rintro x y xy (rfl|ye)
      · exact .inr xy
      exact .inr (p.trans xy ye)
    have same : View r base = View r add := by
      funext x
      apply propext
      refine ⟨fun h => ⟨h.1,.inr h.2⟩,?_⟩
      rintro ⟨m,rfl|b⟩
      · exact False.elim (miss m)
      exact ⟨m,b⟩
    rw [same] at ready
    exact ((ok add closed).mp ready).1 (.inl rfl)
  intro x hx
  apply Classical.byContradiction
  intro miss
  let drop := fun y => base y ∧ ¬ (x = y ∨ p.prior x y)
  have closed : Ideal p drop := by
    rintro y z yz ⟨ze,out⟩
    refine ⟨p.trans yz ze,?_⟩
    rintro (rfl|xy)
    · exact out (.inr yz)
    exact out (.inr (p.trans xy yz))
  have same : View r base = View r drop := by
    funext y
    exact propext ⟨fun h => ⟨h.1,h.2,fun v => miss ⟨y,h.1,h.2,v⟩⟩,
      fun h => ⟨h.1,h.2.1⟩⟩
  rw [same] at ready
  exact (((ok drop closed).mp ready).2 x hx).2 (.inl rfl)

/-- All positive probes can come from different earlier cuts. Only the
test that e is absent has to be fresh at the linearization point. -/
theorem scattered {r d : Cut E} {e} (ok : Enough p r e) (closed : Ideal p d)
    (fresh : ¬d e) (seen : ∀ y, r y → p.prior y e →
      ∃ s : Cut E, s y ∧ ∀ z, s z → d z) : Enabled p d e := by
  refine ⟨fresh,?_⟩
  intro x earlier
  obtain ⟨y,m,h,q⟩ := ok.2 x earlier
  obtain ⟨s,v,t⟩ := seen y m h
  rcases q with rfl|lt
  · exact t _ v
  exact closed x y lt (t _ v)

theorem criterion (r : Cut E) (e : E) : Realizes p r e ↔ Enough p r e := by
  refine ⟨mustSee p,fun h => ?_⟩
  refine ⟨fun z => ¬z e ∧ ∀ y, r y → p.prior y e → z y,?_⟩
  intro d hd
  constructor
  · rintro ⟨miss,seen⟩
    exact scattered p h hd (fun m => miss ⟨h.1,m⟩)
      fun y m yx => ⟨d,(seen y m yx).2,fun _ v => v⟩
  exact fun k => ⟨fun m => k.1 m.2,fun y m yx => ⟨m,k.2 y yx⟩⟩

def Immediate (x e : E) := p.prior x e ∧ ¬ ∃ y, p.prior x y ∧ p.prior y e
def Generated := ∀ x e, p.prior x e →
  ∃ y, Immediate p y e ∧ (x = y ∨ p.prior x y)

theorem least (g : Generated p) (loc : E → A) (grant : A → Prop) (e : E) :
    Realizes p (fun x => grant (loc x)) e ↔
    grant (loc e) ∧ ∀ x, Immediate p x e → grant (loc x) := by
  rw [criterion]
  constructor
  · rintro ⟨m,h⟩
    refine ⟨m,?_⟩
    intro x atEnd
    obtain ⟨y,b,v,rfl|later⟩ := h x atEnd.1
    · exact b
    exact False.elim (atEnd.2 ⟨y,later,v⟩)
  rintro ⟨m,h⟩
  refine ⟨m,?_⟩
  intro x hx
  obtain ⟨y,a,b⟩ := g x e hx
  exact ⟨y,h _ a,a.1,b⟩

/-- Link programs by adding precedence edges before taking transitive
closure. The final edge of a path belongs to one contributor. -/
inductive Path (r : E → E → Prop) : E → E → Prop
  | one {x y} : r x y → Path r x y
  | more {x y z} : Path r x y → r y z → Path r x z

def Checks (r : Cut E) (e : E) (edge : E → E → Prop) :=
  ∀ x, edge x e → Reaches p r e x

theorem link (l h : E → E → Prop) (paths : ∀ x y,
    p.prior x y ↔ Path (fun a b => l a b ∨ h a b) x y) (r : Cut E) (e : E) :
    Realizes p r e ↔ r e ∧ Checks p r e l ∧ Checks p r e h := by
  rw [criterion]
  constructor
  · exact fun a => ⟨a.1,fun x v => a.2 x ((paths x e).mpr (.one (.inl v))),
      fun x v => a.2 x ((paths x e).mpr (.one (.inr v)))⟩
  rintro ⟨a,b,c⟩
  have hit : ∀ x, l x e ∨ h x e → Reaches p r e x := fun x v => v.elim (b x) (c x)
  refine ⟨a,?_⟩
  intro x xe
  cases (paths x e).mp xe with
  | one s => exact hit x s
  | @more y _ xy ye =>
    obtain ⟨z,m,zp,rfl|yz⟩ := hit y ye
    · exact ⟨_,m,zp,.inr ((paths _ _).mpr xy)⟩
    exact ⟨z,m,zp,.inr (p.trans ((paths _ _).mpr xy) yz)⟩

end Koto.OverlapOrder
