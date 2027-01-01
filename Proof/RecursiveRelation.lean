import Std

/-! The cost of a dependency belongs to the observation which makes it.
    A question can include a pair of values, a world and a type position.
    At the same index an equation can read only its immediate dependencies. -/
namespace Koto.RecursiveRelation

variable {Q : Type}

abbrev Body (Q : Type) := (Q → Prop) → Q → Prop

def Reads (edge : Q → Q → Prop) (F : Body Q) : Prop :=
  ∀ q R S, (∀ p, edge p q → (R p ↔ S p)) → (F R q ↔ F S q)

def Solves (F : Body Q) (R : Q → Prop) : Prop := ∀ q, R q ↔ F R q

def Positive (F : Body Q) : Prop :=
  ∀ R S : Q → Prop, (∀ q, R q → S q) → ∀ q, F R q → F S q

variable {edge : Q → Q → Prop} {F G : Body Q} {R S : Q → Prop}

private noncomputable def atQuestion (edge : Q → Q → Prop) (F : Body Q)
    (q : Q) (ask : ∀ p, edge p q → Prop) : Prop :=
  F (fun p => ∃ h : edge p q, ask p h) q

noncomputable def solve (wf : WellFounded edge) (F : Body Q) : Q → Prop :=
  wf.fix (C := fun _ => Prop) (atQuestion edge F)

theorem unfold (wf : WellFounded edge) (reads : Reads edge F) :
    Solves F (solve wf F) := by
  intro q
  conv => lhs; unfold solve; rw [WellFounded.fix_eq]
  apply reads
  intro p h
  exact ⟨fun ⟨_,a⟩ => a, fun a => ⟨h,a⟩⟩

/-- The supplied source must agree only where the selected observation can read it. -/
inductive Needs (edge : Q → Q → Prop) (root : Q) : Q → Prop where
  | here : Needs edge root root
  | read : Needs edge root q → edge p q → Needs edge root p

def Determines (edge : Q → Q → Prop) (root : Q) (keep : Q → Prop) : Prop :=
  ∀ F G : Body Q, Reads edge F → Reads edge G →
    (∀ q, keep q → ∀ T, F T q ↔ G T q) →
    ∀ R S, Solves F R → Solves G S → (R root ↔ S root)

theorem local_solution (wf : WellFounded edge) (root : Q) :
    Determines edge root (Needs edge root) := by
  intro F G reads _ agree R S l r
  suffices ∀ q, Needs edge root q → (R q ↔ S q) from this root .here
  intro q
  induction q using wf.induction with
  | h q ih =>
    intro path
    exact (l q).trans ((reads q R S (fun p d => ih p d (.read path d))).trans
      ((agree q path S).trans (r q).symm))

/-- Sharp for the dependency information alone. A changed equation just
    outside the retained set can send a bit back to the root along a path. -/
theorem least_context (wf : WellFounded edge) (root : Q) (keep : Q → Prop) :
    Determines edge root keep ↔ ∀ p, Needs edge root p → keep p := by
  constructor
  · intro det p path
    apply Classical.byContradiction
    intro missing
    let send : Body Q := fun T q => ∃ i, edge i q ∧ T i
    let seed : Body Q := fun T q => q = p ∨ send T q
    have rs : Reads edge send := by
      intro q A B h
      exact ⟨fun ⟨i,e,a⟩ => ⟨i,e,(h i e).mp a⟩,fun ⟨i,e,b⟩ => ⟨i,e,(h i e).mpr b⟩⟩
    have rt : Reads edge seed := fun q A B h => or_congr Iff.rfl (rs q A B h)
    have equal : ∀ q, keep q → ∀ T, send T q ↔ seed T q := by
      intro q inSet T
      exact ⟨Or.inr,fun h => h.elim (fun e => (missing (e ▸ inSet)).elim) id⟩
    have empty : Solves send (fun _ => False) := by
      intro q
      exact ⟨False.elim,fun ⟨_,_,f⟩ => f⟩
    have sol := unfold wf rt
    have hit : solve wf seed p := (sol p).mpr (.inl rfl)
    apply (det send seed rs rt equal _ _ empty sol).mpr
    have back : ∀ i, Needs edge root i → solve wf seed i → solve wf seed root := by
      intro i reach
      induction reach with
      | here => exact id
      | @read q j _ e ih => exact fun h => ih ((sol q).mpr (.inr ⟨j,e,h⟩))
    exact back p path hit
  · intro contains F G rf rg agree
    exact local_solution wf root F G rf rg fun q h => agree q (contains q h)

theorem unique (wf : WellFounded edge) (reads : Reads edge F)
    (l : Solves F R) (r : Solves F S) : R = S := by
  funext q
  exact propext (local_solution wf q F F reads reads (fun _ _ _ => Iff.rfl) R S l r)

/-- A graph guarantees uniqueness for every body respecting it exactly
    when reads are well founded. Even positive bodies suffice to test this.
    The accessibility predicate and total truth solve the same equations. -/
theorem unique_iff (edge : Q → Q → Prop) :
    (∀ F : Body Q, Reads edge F → Positive F →
      ∃ R, Solves F R ∧ ∀ S, Solves F S → R = S) ↔ WellFounded edge := by
  constructor
  · intro all
    let every : Body Q := fun R q => ∀ p, edge p q → R p
    have reads : Reads edge every := fun _ _ _ h =>
      ⟨fun l p e => (h p e).mp (l p e), fun r p e => (h p e).mpr (r p e)⟩
    have pos : Positive every := fun _ _ h _ f p e => h p (f p e)
    have acc : Solves every (Acc edge) := fun q =>
      ⟨fun a _ e => a.inv e, fun a => .intro q a⟩
    have top : Solves every (fun _ => True) := fun _ => iff_of_true trivial (fun _ _ => trivial)
    obtain ⟨_,_,only⟩ := all every reads pos
    exact .intro fun q => (congrFun ((only _ top).symm.trans (only _ acc)) q) ▸ trivial
  · intro wf F reads _
    exact ⟨_,unfold wf reads,fun _ h => unique wf reads (unfold wf reads) h⟩

def earlier (edge : Q → Q → Prop) := Prod.Lex (α := Nat) (· < ·) edge

theorem ranked (wf : WellFounded edge) : WellFounded (earlier edge) :=
  (Prod.lex Nat.lt_wfRel ⟨edge,wf⟩).wf

theorem ranked_iff : WellFounded (earlier edge) ↔ WellFounded edge := by
  refine ⟨fun wf => .intro fun q => ?_,ranked⟩
  have transfer : ∀ x : Nat × Q, Acc edge x.2 := by
    intro x
    induction x using wf.induction with
    | h x ih =>
      obtain ⟨i,p⟩ := x
      exact .intro p fun y e => ih (i,y) (.right i e)
  exact transfer (0,q)

end Koto.RecursiveRelation

namespace Koto.RecursiveRelation

variable {Q : Type} {F G : Body Q} {R S : Q → Prop}

/-- A question describes two typed values in one supporting proof world.
    Its extensions lower the index or extend persistent evidence. -/
structure Discipline (Q : Type) where
  legal : Q → Prop
  future : Q → Q → Prop

variable {D : Discipline Q}

structure Admits (D : Discipline Q) (R : Q → Prop) : Prop where
  supported : ∀ q, R q → D.legal q
  extend : ∀ q p, D.future q p → R q → R p

def greatest (D : Discipline Q) (F : Body Q) (q : Q) : Prop :=
  ∃ R, Admits D R ∧ (∀ i, R i → F R i) ∧ R q

theorem admissible (D : Discipline Q) (F : Body Q) : Admits D (greatest D F) where
  supported q := fun ⟨_,ok,_,h⟩ => ok.supported q h
  extend q p e := fun ⟨R,ok,post,h⟩ => ⟨R,ok,post,ok.extend q p e h⟩

theorem coinduction (ok : Admits D R) (post : ∀ q, R q → F R q) :
    ∀ q, R q → greatest D F q := fun _ h => ⟨R,ok,post,h⟩

theorem exact_unfold (pos : Positive F) (preserve : ∀ R, Admits D R → Admits D (F R)) :
    Solves F (greatest D F) := by
  have step : ∀ q, greatest D F q → F (greatest D F) q := by
    rintro q ⟨R,ok,post,h⟩
    exact pos R _ (coinduction ok post) q (post q h)
  intro q
  exact ⟨step q,coinduction (preserve _ (admissible D F)) (pos _ _ step) q⟩

theorem agrees_with_guarded (wf : WellFounded edge) (reads : Reads edge F)
    (pos : Positive F) (preserve : ∀ R, Admits D R → Admits D (F R)) :
    greatest D F = solve wf F :=
  unique wf reads (exact_unfold pos preserve) (unfold wf reads)

theorem greatest_mono (le : ∀ T q, F T q → G T q) :
    ∀ q, greatest D F q → greatest D G q := by
  rintro q ⟨R,ok,post,h⟩
  exact ⟨R,ok,fun p v => le R p (post p v),h⟩

/-- If two bodies agree on a closed set of questions then coinduction
    transfers there even when the same-index dependencies have cycles. -/
theorem local_coinduction (root : Q) {edge : Q → Q → Prop}
    (reads : Reads edge F)
    (closed : ∀ q p, D.future q p → Needs edge root q → Needs edge root p)
    (refineAt : ∀ q, Needs edge root q → ∀ T, F T q → G T q) :
    greatest D F root → greatest D G root := by
  rintro ⟨R,ok,post,h⟩
  let T := fun q => Needs edge root q ∧ R q
  have good : Admits D T :=
    ⟨fun q v => ok.supported q v.2,
     fun q p e v => ⟨closed q p e v.1,ok.extend q p e v.2⟩⟩
  refine coinduction good ?_ root ⟨.here,h⟩
  intro q v
  apply refineAt q v.1
  exact (reads q R T fun p e =>
    ⟨fun a => ⟨.read v.1 e,a⟩,And.right⟩).mp (post q v.2)

end Koto.RecursiveRelation
