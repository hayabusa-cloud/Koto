import WeftObstruction

namespace Koto.Weft

variable {S E W S' W' : Type} {p : Plant S E W} {q : Plant S' E W'}
  {d : Demand S W} {f : Demand S' W'} {A B : Calendar E}

/-- Both sides can use different sites, histories, prices, release
policies and decision contracts. Only the context's ports are shared. -/
def replaces (p : Plant S E W) (d : Demand S W) (A : Calendar E)
    (q : Plant S' E W') (f : Demand S' W') (B : Calendar E) :=
  ∀ C : Calendar E, Possible p (fun e s => A e s ∨ C e s) d →
    Possible q (fun e s => B e s ∨ C e s) f

/-- A failed comparison supplies an explicit distinguishing context.
No finiteness, existence of minimal clauses or compactness is required. -/
theorem contextual : replaces p d A q f B ↔
    ∀ r, residual q f B r → ∃ l, residual p d A l ∧ within (attacks p l) (attacks q r) := by
  constructor
  · intro h r k
    apply Classical.byContradiction
    intro n
    have pass : Possible p (fun e s => A e s ∨ ¬ attacks q r e s) d := by
      apply plug.mpr
      intro l z
      exact Classical.byContradiction fun m => n ⟨l,z,fun e s a =>
        Classical.byContradiction fun b => m ⟨e,s,b,a⟩⟩
    obtain ⟨_,_,u,v⟩ := plug.mp (h _ pass) r k
    exact u v
  intro h c g
  apply plug.mpr
  intro r z
  obtain ⟨l,k,i⟩ := h r z
  obtain ⟨e,s,a,b⟩ := plug.mp g l k
  exact ⟨e,s,a,i e s b⟩

def minimal (p : Plant S E W) (d : Demand S W) (A : Calendar E) :=
  Possible p A d ∧ ∀ B, within B A → Possible p B d → within A B

theorem critical (h : Possible p A d) : minimal p d A ↔
    ∀ e s, A e s → ∃ r, bad p d r ∧
      ∀ j t, A j t → attacks p r j t → j = e ∧ t = s := by
  constructor
  · intro g e s a
    let B := fun j t => A j t ∧ ¬ (j = e ∧ t = s)
    have z : ¬ Possible p B d := fun l =>
      (g.2 B (fun _ _ b => b.1) l e s a).2 ⟨rfl,rfl⟩
    exact ⟨_,separate z,fun j t b k => Classical.byContradiction fun n =>
      avoids p B ⟨j,t,⟨b,n⟩,k⟩⟩
  intro g
  refine ⟨h,?_⟩
  intro B inc ok e s a
  obtain ⟨r,z,k⟩ := g e s a
  obtain ⟨j,t,b,m⟩ := transversal.mp ok r z
  obtain ⟨rfl,rfl⟩ := k j t (inc j t b) m
  exact b

/-- Loss is announced before compilation. Each survivor set may choose
its own encoder. This statement does not model an undetected mid-send loss. -/
theorem resilient {F : Calendar E → Prop} :
    (∀ L, F L → Possible p (fun e s => A e s ∧ ¬ L e s) d) ↔
    ∀ r, bad p d r → ∀ L, F L → ¬ within (fun e s => A e s ∧ attacks p r e s) L := by
  constructor
  · intro h r k L z i
    obtain ⟨e,s,⟨a,n⟩,b⟩ := transversal.mp (h L z) r k
    exact n (i e s ⟨a,b⟩)
  intro h L z
  apply transversal.mpr
  intro r k
  exact Classical.byContradiction fun n => h r k L z fun e s a =>
    Classical.byContradiction fun u => n ⟨e,s,⟨a.1,u⟩,a.2⟩

end Koto.Weft
