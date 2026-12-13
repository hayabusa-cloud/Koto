import Proof.Audit

/-! Directed signal placement. Pinned sites fix the ends of a cut.
An unmarked edge propagates an ambiguity. Some edges also have an
independent need for a signal. -/
namespace Koto.SignalCut

abbrev Edges (V : Type) := V → V → Bool

structure Graph (V : Type) where
  edge : Edges V
  pin : V → Option Bool
  mandatory : Edges V

variable {V : Type} (g : Graph V) (budget : Edges V)

/-- Only unpinned sites can change sides. -/
def side (choice : V → Bool) (i : V) := (g.pin i).getD (choice i)

def signals (choice : V → Bool) (i j : V) :=
  g.edge i j && (g.mandatory i j || (side g choice i && !side g choice j))

def Within (a b : Edges V) := ∀ i j, a i j = true → b i j = true

def Fits := ∃ choice, Within (signals g choice) budget

/-- The least set containing the sources and closed under every
edge on which no signal may be sent. Includes paths through cycles. -/
inductive Reached : V → Prop where
  | source {i} : g.pin i = some true → Reached i
  | step {i j} : Reached i → g.edge i j = true → budget i j = false → Reached j

theorem paths : Fits g budget ↔
    (∀ i j, g.edge i j = true → g.mandatory i j = true → budget i j = true) ∧
    ∀ i, Reached g budget i → g.pin i ≠ some false := by
  constructor
  · rintro ⟨choice,ok⟩
    constructor
    · exact fun i j e m => ok i j (by simp [signals,e,m])
    intro i hit sink
    have stay {v} (r : Reached g budget v) : side g choice v = true := by
      induction r with
      | source src => simp [side,src]
      | @step a b _ edge blind ih =>
        cases eq : side g choice b
        · have paid := ok a b (by simp [signals,edge,eq,ih])
          exact blind.symm.trans paid
        · rfl
    simpa [side,sink] using stay hit
  · rintro ⟨must,apart⟩
    classical
    let f := fun i => decide (Reached g budget i)
    have left (i) : side g f i = true ↔ Reached g budget i := by
      unfold side
      cases e : g.pin i with
      | none => simp [f]
      | some b =>
        cases b
        · simp [show ¬ Reached g budget i from fun h => apart i h e]
        · simp [Reached.source (budget := budget) e]
    refine ⟨f,fun i j h => ?_⟩
    simp only [signals,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true'] at h
    rcases h with ⟨e,m|⟨a,b⟩⟩
    · exact must i j e m
    cases blind : budget i j
    · have := (left j).mpr (.step ((left i).mp a) e blind)
      exact b.symm.trans this
    · rfl

#koto_audit paths

/-- A static price per directed edge. A repeated list entry adds
a further charge on the same edge. -/
def price (fees : List (V × V × Nat)) (marked : Edges V) :=
  (fees.map fun (i,j,w) => if marked i j then w else 0).sum

theorem monotone (fees : List (V × V × Nat)) {a b : Edges V} (h : Within a b) :
    price fees a ≤ price fees b := by
  induction fees with
  | nil => exact Nat.le_refl _
  | cons head _ ih =>
    obtain ⟨i,j,w⟩ := head
    simp only [price,List.map_cons,List.sum_cons] at *
    apply Nat.add_le_add _ ih
    cases e : a i j
    · exact Nat.zero_le _
    · simp [h i j e]

variable [DecidableEq V]

private def choose (score : (V → Bool) → Nat) :
    List V → (V → Bool) → (V → Bool)
  | [], f => f
  | i::is, f =>
    let a := choose score is (fun j => if j = i then false else f j)
    let b := choose score is (fun j => if j = i then true else f j)
    if score a ≤ score b then a else b

private theorem best (score : (V → Bool) → Nat) (xs : List V) (f y : V → Bool)
    (same : ∀ i, i ∉ xs → f i = y i) :
    score (choose score xs f) ≤ score y := by
  induction xs generalizing f with
  | nil => exact Nat.le_of_eq (congrArg score (funext fun i => same i (by simp)))
  | cons i is ih =>
    have good := ih (fun j => if j = i then y i else f j) (by
      intro j hj
      by_cases h : j = i
      · simp [h]
      · simp [h,same j (by simp [h,hj])])
    simp only [choose]
    cases e : y i <;> rw [e] at good <;> split <;> omega

/-- Reference optimizer. It explores the free vertices, never the
space of edge subsets or transition tables. -/
def plan (vertices : List V) (fees : List (V × V × Nat)) :=
  choose (fun f => price fees (signals g f))
    (vertices.filter fun v => (g.pin v).isNone) (fun _ => false)

theorem cheapest (vertices : List V) (covers : ∀ i, i ∈ vertices)
    (fees : List (V × V × Nat)) (ok : Fits g budget) :
    price fees (signals g (plan g vertices fees)) ≤ price fees budget := by
  obtain ⟨f,h⟩ := ok
  suffices price fees (signals g (plan g vertices fees)) ≤ price fees (signals g f) from
    Nat.le_trans this (monotone fees h)
  let y := fun i => if (g.pin i).isNone then f i else false
  have eq : signals g f = signals g y := by
    have same : side g f = side g y := by
      funext i
      cases e : g.pin i <;> simp [side,y,e]
    funext i j
    simp only [signals,same]
  rw [eq]
  exact best (fun p => price fees (signals g p)) _ _ y (by
    intro i outside
    simp [List.mem_filter,covers] at outside
    simp [y,outside])

#koto_audit cheapest

end Koto.SignalCut
