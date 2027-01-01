import BraidWorld

namespace Koto.Facet
open Braid
variable {Q E S A V : Type}

/-- Events are occurrence names. Configurations need not be finite.
Distinct paths to a configuration must justify the same future. -/
structure Graph (Q E : Type) where
  start : Q
  arc : Q → E → Q → Prop

inductive Walk (G : Graph Q E) (p : Q) : List E → Q → Prop where
  | nil : Walk G p [] p
  | step {u q e r} : Walk G p u q → G.arc q e r → Walk G p (u ++ [e]) r

def Live (G : Graph Q E) (q : Q) := ∃ u, Walk G G.start u q
def Later (G : Graph Q E) (q r : Q) := ∃ u, Walk G q u r

variable {M : World S A V} {a b : A} {G : Graph Q E} {s : S}
  {row : Q → S} {p q r : Q} {u w : List E} {e : E}

theorem Walk.chain (x : Walk G p u q) (y : Walk G q w r) :
    Walk G p (u ++ w) r := by
  induction y with
  | nil => simpa using x
  | step _ h ih => rw [← List.append_assoc]; exact ih.step h

theorem initial (G : Graph Q E) : Live G G.start := ⟨[],.nil⟩
theorem Live.step (l : Live G q) (a : G.arc q e r) : Live G r :=
  l.elim fun u x => ⟨u ++ [e],x.step a⟩

theorem Live.later (l : Live G q) (f : Later G q r) : Live G r := by
  obtain ⟨u,x⟩ := l
  obtain ⟨w,y⟩ := f
  exact ⟨u++w,x.chain y⟩

structure Labels (E A V : Type) where
  op : E → A
  emit : E → V

structure Model (M : World S A V) (s : S) (G : Graph Q E) (P : Labels E A V)
    (row : Q → S) : Prop where
  start : Same M s (row G.start)
  move : ∀ {q e r}, Live G q → G.arc q e r →
    M.answer (row q) (P.op e) = P.emit e ∧ Same M (M.next (row q) (P.op e)) (row r)

/-- Every finite prefix has the specified immediate replies and
agrees on every continuation with any other path to the same cut. -/
def Contract (M : World S A V) (s : S) (G : Graph Q E) (P : Labels E A V) :=
  ∀ q u, Walk G G.start u q →
    replies M s (u.map P.op) = u.map P.emit ∧
    ∀ w, Walk G G.start w q → Same M (reach M s (u.map P.op)) (reach M s (w.map P.op))

variable {P : Labels E A V}

theorem Model.walk (m : Model M s G P row) (h : Walk G G.start u q) :
    replies M s (u.map P.op) = u.map P.emit ∧ Same M (reach M s (u.map P.op)) (row q) := by
  induction h with
  | nil => exact ⟨rfl,m.start⟩
  | @step u q e r l a ih =>
    obtain ⟨x,y⟩ := m.move ⟨_,l⟩ a
    rw [List.map_append,List.map_append,repliesAppend,reachAppend,ih.1]
    simp only [List.map_cons,List.map_nil,replies,reach,ih.2.answer,x]
    exact ⟨trivial,(ih.2.next _).trans y⟩

theorem Model.contract (m : Model M s G P row) : Contract M s G P :=
  fun _ _ h => ⟨(m.walk h).1,fun _ k => (m.walk h).2.trans (m.walk k).2.symm⟩

theorem represent : Contract M s G P ↔ ∃ row, Model M s G P row := by
  refine ⟨fun h => ?_,fun ⟨_,m⟩ => m.contract⟩
  classical
  let f := fun q => if l : Live G q then reach M s ((Classical.choose l).map P.op) else s
  have agree {q u} (z : Walk G G.start u q) : Same M (reach M s (u.map P.op)) (f q) := by
    have l : Live G q := ⟨u,z⟩
    simp only [f,dite_eq_left l]
    exact (h _ _ z).2 _ (Classical.choose_spec l)
  refine ⟨f,agree .nil,?_⟩
  intro q e r l a
  obtain ⟨u,x⟩ := l
  have t := (h _ _ (x.step a)).1
  rw [List.map_append,List.map_append,repliesAppend,(h _ _ x).1] at t
  have y := agree (x.step a)
  rw [List.map_append,reachAppend] at y
  exact ⟨((agree x).answer _).symm.trans (List.cons.inj (List.append_cancel_left t)).1,
    ((agree x).next _).symm.trans y⟩

end Koto.Facet
