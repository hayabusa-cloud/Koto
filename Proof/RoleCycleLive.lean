import Proof.RoleCycleGraph

/-! Move the observation point from entry to any reached residual. The
    argument uses the actual answered prefix, even when role names alias. -/
namespace Koto.RecursiveFunctions.Usage.Roles.Cycle
open Koto.OpenHandler.Discard Koto.OpenHandler.Discard.Recursive

/-- Cancellation holds for arbitrary role terms. Equal visible words need
    not identify a unique source term or even a unique local call count. -/
theorem after_path (p : Path n e a u z) (name : Fin n → α) (w : List α) (b : Boundary) :
    (requests z name).cut w b ↔ (requests e name).cut (u.map name ++ w) b := by
  constructor
  · rintro ⟨v,k,m,q,rfl,ret⟩
    exact ⟨u++v,_,m,p.append q,(List.map_append ..).symm,ret⟩
  · rintro ⟨v,k,m,q,eq,ret⟩
    rcases p.compare q with ⟨_,s,t,_,rfl⟩ | ⟨_,s,t,_,rfl⟩
    · rw [List.map_append] at eq
      exact ⟨s,_,m,t,List.append_cancel_left eq,ret⟩
    · have lengths := congrArg List.length eq
      simp only [List.length_append,List.length_map] at lengths
      have empty : w = [] := List.eq_nil_of_length_eq_zero (by omega)
      refine ⟨[],_,z,.stop,empty,fun r => ?_⟩
      exact (t.of_value ((ret r).symm ▸ Value.var)).2.2.trans (ret r)

variable [DecidableEq α] {c : Cycle (Fin n)} {d : Cycle (Fin m)}

private theorem arrives (h : c.Certifies e) (name : Fin n → α) (p : Residual n e) :
    ((c.map name).graph.reached (p.word.map name)).isSome = true := by
  change (c.map name).graph.source.cut (p.word.map name) .pending
  rw [h.source]
  exact ⟨_,_,_,p.path,rfl,by simp⟩

/-- The position depends only on the answered names. No saved source
    frame, token value or local step count enters this lookup. -/
def position (h : c.Certifies e) (name : Fin n → α) (p : Residual n e) : (c.map name).Cursor :=
  ((c.map name).graph.reached (p.word.map name)).get (arrives h name p)

def future (h : c.Certifies e) (name : Fin n → α) (p : Residual n e) :=
  { (c.map name).graph with initial := position h name p }

theorem future_exact (h : c.Certifies e) (name : Fin n → α) (p : Residual n e) :
    (future h name p).source = requests p.remaining name := by
  suffices (future h name p).source.cut = (requests p.remaining name).cut from
    congrArg (OpenHandler.Discard.Recursive.Source.mk True) this
  funext w b
  apply propext
  rw [after_path p.path,← h.source]
  let g := (c.map name).graph
  change g.visible (w.foldl g.step (some (position h name p))) b = true ↔
    g.visible ((p.word.map name ++ w).foldl g.step (some g.initial)) b = true
  rw [List.foldl_append,position,Option.some_get]
  rfl

/-- Different histories, interfaces and initial protocols can have the
    same continuation. Compare just the two current finite graphs. -/
theorem compare_live (left : c.Certifies e) (right : d.Certifies z)
    (g : Fin n → α) (f : Fin m → α) (p : Residual n e) (q : Residual m z)
    (alphabet : Enumeration α) {R : α → Type} (reply : ∀ a, R a) :
    Graph.compare alphabet (future left g p) (future right f q) = none ↔
      Indistinguishable (requests p.remaining g) (requests q.remaining f) R := by
  rw [Graph.compare_clients reply,future_exact,future_exact]

/-- A negative answer supplies a concrete distinguishing installation. -/
theorem distinguish_live (left : c.Certifies e) (right : d.Certifies z)
    (g : Fin n → α) (f : Fin m → α) (p : Residual n e) (q : Residual m z)
    (alphabet : Enumeration α) {R : α → Type} (reply : ∀ a, R a)
    (hit : Graph.compare alphabet (future left g p) (future right f q) = some diff) :
    ¬(Allows (requests p.remaining g) (Graph.witness reply diff) ↔
      Allows (requests q.remaining f) (Graph.witness reply diff)) := by
  simpa only [future_exact] using Graph.witness_separates reply alphabet _ _ hit

/-- A report must support a receiver chosen after the handoff. -/
def Adequate (name : Fin n → α) (R : α → Type) (send : Residual n e → Msg) : Prop :=
  ∀ {Y : Type} (s : TestStack R Unit Y), ∃ read : Msg → Prop,
    ∀ p, read (send p) ↔ Allows (requests p.remaining name) s

theorem adequate_iff (h : c.Certifies e) (name : Fin n → α)
    (alphabet : Enumeration α) {R : α → Type} (reply : ∀ a, R a) (send : Residual n e → Msg) :
    Adequate name R send ↔ ∀ p q, send p = send q →
      Graph.compare alphabet (future h name p) (future h name q) = none := by
  simp only [compare_live h h name name _ _ alphabet reply]
  constructor
  · intro ok p q eq Y s
    obtain ⟨read,spec⟩ := ok s
    rw [← spec,← spec,eq]
  · intro ok Y s
    refine ⟨fun v => ∃ q, send q = v ∧ Allows (requests q.remaining name) s,fun p => ?_⟩
    exact ⟨fun ⟨q,eq,yes⟩ => (ok q p eq s).mp yes,fun yes => ⟨p,rfl,yes⟩⟩

theorem position_adequate (h : c.Certifies e) (name : Fin n → α) (R : α → Type) :
    Adequate name R (position h name) := by
  intro Y s
  refine ⟨fun q => Allows { (c.map name).graph with initial := q }.source s,fun p => ?_⟩
  rw [← future_exact h name p]
  rfl

end Koto.RecursiveFunctions.Usage.Roles.Cycle
