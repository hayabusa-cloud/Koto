import FurlOnly

/-! A queue limit is a set of edges in the surrounding dependency
graph. Compute them before linking hosts. No local progress assumption
or arbitrary global order is needed. -/
namespace Koto.FurlSpace
open RippleCut FurlCause FurlHead FurlQueue FurlFlow

variable {E P X : Type} {d : Edge E}

structure Pipe (d : Edge E) (P : Type) where
  face : Boundary d
  distinct : ∀ i j, i < j → face.emit i ≠ face.emit j
  port : Nat → P
  watch : Nat → P → Prop
  safe : Safe (project face) port watch
  cap : P → Nat
  pos : ∀ p, 0 < cap p

variable (b : Pipe d P)

def Enough (j : Nat) (l : List Nat) := l.Nodup ∧ b.cap (b.port j) ≤ l.length ∧
  ∀ k, k ∈ l → b.port k = b.port j

def Full (s : Seen E) (j : Nat) :=
  ∃ l, Enough b j l ∧ ∀ k, k ∈ l → s (b.face.emit k) ∧ ¬ s (b.face.take k)

def Credit (i j : Nat) :=
  ∃ l, Enough b j l ∧ ∀ k, k ∈ l → i ≤ k ∧ k < j

theorem before (s : Seen E) (cl : Closed d s) (j) (r : Ready d s (b.face.emit j))
    (k) (eq : b.port k = b.port j) : s (b.face.emit k) ↔ k < j := by
  constructor
  · intro m
    rcases Nat.lt_trichotomy k j with h|h|h
    · exact h
    · exact False.elim (r.1 (h ▸ m))
    have a := ordered _ _ _ b.safe h eq.symm
    exact False.elim (r.1 (a.2 _ cl m))
  intro h
  have a := ordered _ _ _ b.safe h eq
  have y := a.2 _ (extend cl r) (.inl rfl)
  exact y.resolve_left (b.distinct k j h)

theorem free (s) (cl : Closed d s) (j) (r : Ready d s (b.face.emit j)) :
    ¬ Full b s j ↔ ∀ i, Credit b i j → s (b.face.take i) := by
  classical
  constructor
  · rintro no i ⟨l,ok,range⟩
    apply Classical.byContradiction
    intro n
    apply no
    refine ⟨l,ok,?_⟩
    intro k m
    have h := range k m
    exact ⟨(before b s cl j r k (ok.2.2 k m)).mpr h.2,
      fun t => n (b.face.serial i k h.1 _ cl t)⟩
  rintro ready ⟨l,ok,h⟩
  have ne : l ≠ [] := by
    have pos := Nat.lt_of_lt_of_le (b.pos _) ok.2.1
    exact List.ne_nil_of_length_pos pos
  refine (h _ (List.min_mem ne)).2 (ready _ ⟨l,ok,?_⟩)
  intro k m
  exact ⟨List.min_le_of_mem m,(before b s cl j r k (ok.2.2 k m)).mp (h k m).1⟩

theorem physical {s n} (a : atFront b.face s n) (x : Nat → X) (q : FIFO P X)
    (m : Rep (project b.face) b.port x ⟨s ∘ b.face.emit,n⟩ q) (j) :
    Full b s j ↔ b.cap (b.port j) ≤ (q (b.port j)).length := by
  obtain ⟨l,e,ord,u⟩ := m.fifo (b.port j)
  rw [e,List.length_map]
  constructor
  · rintro ⟨k,ok,h⟩
    refine Nat.le_trans ok.2.1 (ok.1.length_le_of_subset ?_)
    intro i v
    exact (u i).mpr ⟨⟨(h i v).1,Nat.le_of_not_gt fun lt =>
      (h i v).2 ((a.2 i).mpr lt)⟩,ok.2.2 i v⟩
  intro ge
  refine ⟨l,⟨List.Pairwise.imp (fun lt => Nat.ne_of_lt lt) ord,ge,
    fun i v => ((u i).mp v).2⟩,?_⟩
  intro i v
  have p := ((u i).mp v).1
  exact ⟨p.1,fun h => Nat.not_le_of_gt ((a.2 i).mp h) p.2⟩

end Koto.FurlSpace
