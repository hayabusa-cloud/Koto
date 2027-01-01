import MastSpan

/-! No clock or negative delivery observation. A local decision must
be justified in every world consistent with the facts already seen. -/
namespace Koto.MastView
open RippleCut MastNet

structure System (A H S V : Type) where
  sense : A → H → S
  knows : A → A → Prop
  act : A → H → Option V

variable {A H S V : Type} (m : System A H S V) (w : H)

def present (i) := m.act i w ≠ none

def Looks (s : Seen A) (i : A) (z : H) :=
  m.sense i w = m.sense i z ∧ ∀ j, s j → m.knows i j → m.act j w = m.act j z

def rules : Rules A where
  ready s i := present m w i ∧ ∀ z, Looks m w s i z → m.act i w = m.act i z
  mono sub _ h := ⟨h.1,fun z a => h.2 z ⟨a.1,fun j b => a.2 j (sub j b)⟩⟩

/-- Every member has its own indistinguishable alternative. The
alternative worlds need not coincide or themselves cause a deadlock. -/
def Obstruction (b : Seen A) :=
  ∀ i, b i → present m w i ∧ ∃ z,
    Looks m w (fun j => present m w j ∧ ¬ b j) i z ∧ m.act i w ≠ m.act i z

theorem upper : Sub (reach (rules m w) empty) (present m w) :=
  least _ _ (fun _ => False.elim) (fun _ h => h.1)

theorem blocked (i : A) :
    (present m w i ∧ ¬ reach (rules m w) empty i) ↔
      ∃ b, Obstruction m w b ∧ b i := by
  constructor
  · intro h
    let b := fun j => present m w j ∧ ¬ reach (rules m w) empty j
    refine ⟨b,?_,h⟩
    intro j hj
    refine ⟨hj.1,Classical.byContradiction ?_⟩
    intro no
    apply hj.2
    refine stable _ _ j ⟨hj.1,?_⟩
    intro z hz
    apply Classical.byContradiction
    intro e
    exact no ⟨z,⟨hz.1,fun a ha => hz.2 _ (Classical.byContradiction
      fun n => ha.2 ⟨ha.1,n⟩)⟩,e⟩
  rintro ⟨b,h,hi⟩
  have sub : Sub (reach (rules m w) empty) (fun j => present m w j ∧ ¬ b j) := by
    refine least _ _ (fun _ => False.elim) ?_
    intro j ok
    refine ⟨ok.1,?_⟩
    intro j'
    obtain ⟨z,look,diff⟩ := (h j j').2
    exact diff (ok.2 z look)
  exact ⟨(h i hi).1,fun r => (sub i r).2 hi⟩

/-- Successful executions need no guessed global ordering. -/
theorem total (pool : List A) (cover : ∀ i, present m w i → i ∈ pool) :
    (∃ order, MastNet.Steps (rules m w) empty order (present m w)) ↔
      ∀ b, Obstruction m w b → ∀ i, ¬ b i := by
  constructor
  · rintro ⟨order,run⟩ b h i p
    have a := start (rules m w) (present m w) i (h i p).1
    rw [invariant _ run] at a
    exact ((blocked m w i).mpr ⟨b,h,p⟩).2 a
  intro ok
  obtain ⟨order,run⟩ := finish (rules m w) (base:=empty) pool
    (fun i m' _ => cover i (upper m w i m'))
  have eq : reach (rules m w) empty = present m w := by
    funext i
    refine propext ⟨upper m w i,fun a => Classical.byContradiction fun no => ?_⟩
    obtain ⟨b,h,p⟩ := (blocked m w i).mp ⟨a,no⟩
    exact ok b h i p
  exact ⟨order,eq ▸ run⟩

variable [DecidableEq S] [DecidableEq V] [DecidableRel m.knows]

def decideAt (env : List H) (visible : List A) (i : A) :=
  (m.act i w).isSome && env.all (fun z =>
    decide (m.sense i w ≠ m.sense i z) ||
    visible.any (fun j => decide (m.knows i j) && decide (m.act j w ≠ m.act j z)) ||
    decide (m.act i w = m.act i z))

theorem decision (env : List H) (cover : ∀ z, z ∈ env) (visible : List A) (i) :
    decideAt m w env visible i ↔ (rules m w).ready (· ∈ visible) i := by
  simp only [decideAt,Bool.and_eq_true,Option.isSome_iff_ne_none,List.all_eq_true,
    Bool.or_eq_true,decide_eq_true_eq,List.any_eq_true,rules,present]
  refine and_congr_right fun _ => ⟨?_,?_⟩
  · intro h z hz
    rcases h z (cover z) with (a|⟨j,v,k,e⟩)|a
    · exact False.elim (a hz.1)
    · exact False.elim (e (hz.2 j v k))
    exact a
  intro h z _
  by_cases a : m.sense i w = m.sense i z
  · by_cases b : ∃ j ∈ visible, m.knows i j ∧ m.act j w ≠ m.act j z
    · exact .inl (.inr b)
    exact .inr (h z ⟨a,fun j m' k => Classical.byContradiction fun n => b ⟨j,m',k,n⟩⟩)
  exact .inl (.inl a)

end Koto.MastView
