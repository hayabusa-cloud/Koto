import FacetPath

namespace Koto.Facet
open Braid
variable {Q E S A V : Type}

/-- A gate may open early. Once open it must tolerate arbitrarily
many old steps before the new event fires. -/
def Persistent (G : Graph Q E) (g : Q → Prop) :=
  ∀ {q e r}, Live G q → G.arc q e r → g q → g r

inductive Cross (G : Graph Q E) (g : Q → Prop) :
    Q × Bool → Option E → Q × Bool → Prop where
  | old {q e r d} : G.arc q e r → Cross G g (q,d) (some e) (r,d)
  | fire {q} : g q → Cross G g (q,false) none (q,true)

def insert (G : Graph Q E) (g : Q → Prop) : Graph (Q × Bool) (Option E) :=
  ⟨(G.start,false),Cross G g⟩

def attach (P : Labels E A V) (b : A) (v : V) : Labels (Option E) A V :=
  ⟨fun e => Option.elim e b P.op,fun e => Option.elim e v P.emit⟩

def lifted (M : World S A V) (row : Q → S) (b : A) (p : Q × Bool) :=
  if p.2 then M.next (row p.1) b else row p.1

/-- Check only original rows, one old edge at a time. -/
def Good (M : World S A V) (G : Graph Q E) (P : Labels E A V) (row : Q → S)
    (b : A) (v : V) (q : Q) :=
  M.answer (row q) b = v ∧
  ∀ e r, G.arc q e r →
    M.answer (M.next (row q) b) (P.op e) = P.emit e ∧
    Same M (M.next (M.next (row q) b) (P.op e)) (M.next (row r) b)

variable {M : World S A V} {a b : A} {G : Graph Q E} {s : S}
  {row : Q → S} {p q r : Q} {u w : List E} {e : E}

variable {P : Labels E A V} {v : V} {g : Q → Prop}

theorem oldLive (g : Q → Prop) (l : Live G q) : Live (insert G g) (q,false) := by
  obtain ⟨u,x⟩ := l
  induction x with
  | nil => exact initial _
  | step _ y ih => exact ih.step (Cross.old y)

theorem shape (a : Persistent G g) {i : Q × Bool} (l : Live (insert G g) i) :
    Live G i.1 ∧ (i.2 = true → g i.1) := by
  obtain ⟨_,x⟩ := l
  induction x with
  | nil => exact ⟨initial _,fun e => (Bool.false_ne_true e).elim⟩
  | step _ y ih =>
    cases y with
    | old z => exact ⟨ih.1.step z,fun d => a ih.1 z (ih.2 d)⟩
    | fire p => exact ⟨ih.1,fun _ => p⟩

theorem promote (m : Model M s G P row) (a : Persistent G g)
    (ok : ∀ q, Live G q → g q → Good M G P row b v q) :
    Model M s (insert G g) (attach P b v) (lifted M row b) := by
  refine ⟨m.start,?_⟩
  intro i e j l x
  have h := shape a l
  cases x with
  | @old p e r d y =>
    cases d
    · exact m.move h.1 y
    · exact (ok _ h.1 (h.2 rfl)).2 _ _ y
  | fire t => exact ⟨(ok _ h.1 t).1,.refl _ _⟩

variable {f : Q × Bool → S}

theorem beforeFire (m : Model M s G P row)
    (n : Model M s (insert G g) (attach P b v) f) (l : Live G q) :
    Same M (row q) (f (q,false)) := by
  obtain ⟨_,x⟩ := l
  induction x with
  | nil => exact m.start.symm.trans n.start
  | @step u p e r h y ih =>
    have old := (m.move ⟨_,h⟩ y).2
    have new := (n.move (oldLive g ⟨_,h⟩) (Cross.old y)).2
    exact old.symm.trans ((ih.next (P.op e)).trans new)

theorem afterFire (m : Model M s G P row)
    (n : Model M s (insert G g) (attach P b v) f) (l : Live G q) (t : g q) :
    M.answer (row q) b = v ∧ Same M (M.next (row q) b) (f (q,true)) := by
  have k := beforeFire m n l
  have d := n.move (oldLive g l) (Cross.fire t)
  exact ⟨(k.answer b).trans d.1,(k.next b).trans d.2⟩

theorem forced (m : Model M s G P row) (a : Persistent G g)
    (n : Model M s (insert G g) (attach P b v) f) (l : Live G q) (t : g q) :
    Good M G P row b v q := by
  obtain ⟨ans,y⟩ := afterFire m n l t
  refine ⟨ans,?_⟩
  intro e r h
  have w := (afterFire m n (l.step h) (a l h t)).2
  have d := n.move ((oldLive g l).step (Cross.fire t)) (Cross.old h)
  exact ⟨(y.answer _).trans d.1,(y.next _).trans (d.2.trans w.symm)⟩

theorem insertion (m : Model M s G P row) (a : Persistent G g) :
    Contract M s (insert G g) (attach P b v) ↔
    ∀ q, Live G q → g q → Good M G P row b v q := by
  rw [represent]
  exact ⟨fun ⟨_,n⟩ _ l t => forced m a n l t,fun h => ⟨_,promote m a h⟩⟩

end Koto.Facet
