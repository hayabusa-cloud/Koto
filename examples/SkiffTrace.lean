import SkiffInterface

namespace Koto.Skiff
variable {E P S : Type}

def showAt (z : Summary P S) (u : Mark P) :=
  Cut z.prior u ∧ Small u ∧ ∀ a, u a → z.live a

def hull (R : Order E) (p : P → E) (u : Mark P) : Mark E :=
  fun y => ∃ a, u a ∧ R (p a) y

def projects (p : P → E) (v : Mark E) (u : Mark P) := ∀ a, v (p a) ↔ u a

variable {R : Order E} {p : P → E} {loc : E → S} {C : Permit S} {u : Mark P}

theorem least (g : showAt (see C R p loc) u) :
    Built R (atSites C loc) (hull R p u) ∧ projects p (hull R p u) u := by
  obtain ⟨c,f,t⟩ := g
  refine ⟨realizable.mpr ⟨?_,?_,?_⟩,?_⟩
  · rintro x y ⟨a,h,r⟩ s
    exact ⟨a,h,R.via r s⟩
  · exact Small.family (s := fun a => R (p a)) f (fun a h => (t a h).built.small)
  · rintro y ⟨a,h,r⟩
    exact ((live _).mp (t a h)).2 y r
  exact fun a => ⟨fun ⟨_,h,r⟩ => c h r,fun h => ⟨a,h,R.self _⟩⟩

theorem visible {v : Mark E} (inj : Separate p) (g : Built R (atSites C loc) v)
    (e : projects p v u) : showAt (see C R p loc) u := by
  refine ⟨fun a b h r => (e b).mp (g.cut ((e a).mpr h) r),?_,
    fun a h => ⟨v,g,(e a).mpr h⟩⟩
  by_cases a : ∃ i, u i
  · exact (Small.pre inj a.choose g.small).sub (fun i => (e i).mpr)
  exact ⟨[],fun i h => False.elim (a ⟨i,h⟩)⟩

def Plays (R : Order E) (A : Permit E) (p : P → E) (u : Nat → Mark P) :=
  ∃ v : Nat → Mark E, Built R A (v 0) ∧
    ∀ n, Run R A (v n) (v (n+1)) ∧ projects p (v n) (u n)

/-- Checkpoints are sampled after arbitrary finite batches, including idle batches.
The same hidden execution must explain the entire stream. -/
theorem checkpoints (inj : Separate p) (u : Nat → Mark P) :
    Plays R (atSites C loc) p u ↔
    ∀ n, showAt (see C R p loc) (u n) ∧ Sub (u n) (u (n+1)) := by
  constructor
  · rintro ⟨v,b,t⟩
    have k : ∀ n, Built R (atSites C loc) (v n) := by
      intro n
      induction n with
      | zero => exact b
      | succ n ih => exact Run.join ih (t n).1
    exact fun n => ⟨visible inj (k n) (t n).2,fun a h =>
      ((t (n+1)).2 a).mp ((t n).1.keep _ (((t n).2 a).mpr h))⟩
  intro g
  refine ⟨fun n => hull R p (u n),(least (g 0).1).1,fun n => ⟨?_,(least (g n).1).2⟩⟩
  apply (least (g (n+1)).1).1.extend (least (g n).1).1.cut
  rintro y ⟨a,h,r⟩
  exact ⟨a,(g n).2 _ h,r⟩

theorem client (inj : Separate p) (h : Edges P) (u : Nat → Mark P) :
    Plays (link R p h) (atSites C loc) p u ↔
    ∀ n, showAt (revise C (see C R p loc) h) (u n) ∧ Sub (u n) (u (n+1)) := by
  rw [checkpoints inj,compose C R p loc h inj]

end Koto.Skiff
