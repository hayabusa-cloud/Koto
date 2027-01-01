import MastSignal

/-! A single selection function per station, uniform across worlds and
execution histories. Its arguments contain only local input and positive
publications. It can be synthesized extensionally by choice. -/
namespace Koto.MastChoice
open MastView MastNet MastSignal MastExec RippleCut

variable {A H S V : Type} (m : System A H S V) (jobs : A → Site H)

structure Info (A S V : Type) where
  sense : S
  facts : A → V → Prop

def observe (w : H) (s : Seen A) (i : A) : Info A S V :=
  ⟨m.sense i w,fun j v => s j ∧ m.knows i j ∧ m.act j w = some v⟩

def matchesAt (i : A) (obs : Info A S V) (z : H) :=
  obs.sense = m.sense i z ∧ ∀ j v, obs.facts j v → m.act j z = some v

theorem possible (w : H) (s : Seen A) (i : A) (sub : Sub s (present m w)) :
    matchesAt m i (observe m w s i) = Looks m w s i := by
  funext z
  apply propext
  constructor
  · intro h
    refine ⟨h.1,fun j p k => ?_⟩
    obtain ⟨v,hv⟩ := Option.ne_none_iff_exists'.mp (sub j p)
    exact hv.trans (h.2 j v ⟨p,k,hv⟩).symm
  exact fun h => ⟨h.1,fun j _ p => (h.2 j p.1 p.2.1).symm.trans p.2.2⟩

def safe (i : A) (obs : Info A S V) (a : V × Back (jobs i).tree) :=
  ∀ z, matchesAt m i obs z → m.act i z = some a.1 ∧ Serves (jobs i) a.2 z

noncomputable def select (i : A) (obs : Info A S V) : Option (V × Back (jobs i).tree) := by
  classical
  exact if p : ∃ a, safe m jobs i obs a then some p.choose else none

theorem exact (w : H) (s : Seen A) (i : A) (sub : Sub s (present m w)) :
    (select m jobs i (observe m w s i)).isSome ↔ (network m w jobs).ready s i := by
  classical
  have eq : (select m jobs i (observe m w s i)).isSome ↔
      ∃ a, safe m jobs i (observe m w s i) a := by
    unfold select
    split <;> simp_all
  rw [eq]
  simp only [safe,possible m w s i sub]
  constructor
  · rintro ⟨⟨v,b⟩,h⟩
    have hw := (h w ⟨rfl,fun _ _ _ => rfl⟩).1
    exact ⟨⟨by simp [present,hw],fun z hz => hw.trans (h z hz).1.symm⟩,
      b,fun z hz => (h z hz).2⟩
  rintro ⟨⟨p,h⟩,b,hb⟩
  obtain ⟨v,hv⟩ := Option.ne_none_iff_exists'.mp p
  exact ⟨(v,b),fun z hz => ⟨(h z hz).symm.trans hv,hb z hz⟩⟩

theorem valid (i : A) (obs : Info A S V) (a) (h : select m jobs i obs = some a) :
    safe m jobs i obs a := by
  unfold select at h
  split at h
  next p => exact Option.some.inj h ▸ p.choose_spec
  contradiction

theorem complete (w : H) (pool : List A) (cover : ∀ i, present m w i → i ∈ pool) :
    (∃ xs, MastNet.Steps (network m w jobs) empty xs (present m w)) ↔
      ∀ b, Stalled m w jobs b → ∀ i, ¬ b i := by
  constructor
  · rintro ⟨xs,run⟩ b h i p
    have a := start (network m w jobs) (present m w) i (h i p).1
    rw [invariant _ run] at a
    exact ((obstruction m w jobs i).mpr ⟨b,h,p⟩).2 a
  intro ok
  obtain ⟨xs,run⟩ := finish (network m w jobs) (base:=empty) pool
    (fun i v _ => cover i (below m w jobs i v))
  have eq : reach (network m w jobs) empty = present m w := by
    funext i
    refine propext ⟨below m w jobs i,fun a => Classical.byContradiction fun no => ?_⟩
    obtain ⟨b,h,p⟩ := (obstruction m w jobs i).mp ⟨a,no⟩
    exact ok b h i p
  exact ⟨xs,eq ▸ run⟩

end Koto.MastChoice
