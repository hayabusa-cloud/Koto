import MastPath

/-! Feedback among upgrades. At a station, the publication must be
known and one return program must serve every remaining alternative.
The environment can know which query it issues. Stations need not
share alphabets, topologies, state representations or code. -/
namespace Koto.MastSignal
open MastView MastNet MastCut MastFront MastPath MastExec RippleCut

structure Site (H : Type) where
  X : Type
  E : Type
  Y : Type
  O : Type
  U : Type
  D : Type
  tree : MastTree.Tree X Y U D
  key : X → U
  front : Front tree key
  widths : Sized tree
  input : X
  env : E
  task : H → Task X E Y O

variable {A H S V : Type} (job : Site H) (possible : H → Prop)

def Serves (b : Back job.tree) (z : H) :=
  ∃ (reply : job.U → job.E → job.D) (out : job.U → job.E → job.O),
    ∀ x e, out (job.key x) e = (job.task z).away x e ∧
      after job.front b x (reply (job.key x) e) = (job.task z).here x e

def Uniform := ∃ b, ∀ z, possible z → Serves job b z
def Failure := Fault job.front (menu fun z : Subtype possible => job.task z.val)

theorem localLaw (w : H) (m : possible w) : Uniform job possible ↔ ¬ Failure job possible := by
  unfold Failure
  rw [← replace _ _ job.widths job.input (⟨w,m⟩,job.env)]
  constructor
  · rintro ⟨b,h⟩
    have a (z : Subtype possible) := h z.val z.property
    refine ⟨b, fun i p => (a p.1).choose i p.2,fun i p => (a p.1).choose_spec.choose i p.2,?_⟩
    rintro x ⟨z,e⟩
    simp only [report]
    exact (a z).choose_spec.choose_spec x e
  rintro ⟨b,d,g,h⟩
  refine ⟨b,fun z p => ⟨fun i e => d i (⟨z,p⟩,e),fun i e => g i (⟨z,p⟩,e),?_⟩⟩
  intro x e
  simpa only [report,menu,after] using h x (⟨z,p⟩,e)

variable (m : System A H S V) (w : H) (jobs : A → Site H)

def network : Rules A where
  ready s i := (rules m w).ready s i ∧ Uniform (jobs i) (Looks m w s i)
  mono sub i h := by
    obtain ⟨b,ok⟩ := h.2
    exact ⟨(rules m w).mono sub i h.1,b,fun z p =>
      ok z ⟨p.1,fun j v => p.2 j (sub _ v)⟩⟩

def Outside (b : Seen A) := fun j => present m w j ∧ ¬ b j

def Stalled (b : Seen A) :=
  ∀ i, b i → present m w i ∧
    ((∃ z, Looks m w (Outside m w b) i z ∧ m.act i w ≠ m.act i z) ∨
      Failure (jobs i) (Looks m w (Outside m w b) i))

theorem below : Sub (reach (network m w jobs) empty) (present m w) :=
  least _ _ (fun _ => False.elim) (fun _ h => h.1.1)

theorem stalled (b : Seen A) (sub : Sub b (present m w)) :
    Stalled m w jobs b ↔ Closed (network m w jobs) (Outside m w b) := by
  constructor
  · intro h i r
    refine ⟨r.1.1,fun bi => ?_⟩
    rcases (h i bi).2 with ⟨z,hz,ne⟩|bad
    · exact ne (r.1.2 z hz)
    exact (localLaw _ _ w ⟨rfl,fun _ _ _ => rfl⟩).mp r.2 bad
  intro closed i bi
  refine ⟨sub _ bi,Classical.byContradiction fun no => ?_⟩
  exact (closed i ⟨⟨sub _ bi,fun z p =>
    Classical.byContradiction fun ne => no (.inl ⟨z,p,ne⟩)⟩,
    (localLaw _ _ w ⟨rfl,fun _ _ _ => rfl⟩).mpr (fun bad => no (.inr bad))⟩).2 bi

theorem obstruction (i) :
    (present m w i ∧ ¬ reach (network m w jobs) empty i) ↔ ∃ b, Stalled m w jobs b ∧ b i := by
  let r := reach (network m w jobs) empty
  constructor
  · intro h
    refine ⟨Outside m w r,(stalled _ _ _ _ (fun _ p => p.1)).mpr ?_,h⟩
    have eq : Outside m w (Outside m w r) = r := by
      funext j
      exact propext ⟨fun a => Classical.byContradiction fun no => a.2 ⟨a.1,no⟩,
        fun p => ⟨below m w jobs j p,fun a => a.2 p⟩⟩
    rw [eq]
    exact stable _ _
  rintro ⟨b,h,p⟩
  have c := (stalled m w jobs b (fun j a => (h j a).1)).mp h
  exact ⟨(h _ p).1,fun run => (least _ _ (fun _ => False.elim) c i run).2 p⟩

end Koto.MastSignal
