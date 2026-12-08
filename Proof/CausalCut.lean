import Proof.ReleasePlan

/-! Lane prefixes consistent with independently enforced event prerequisites. -/

namespace Koto.Lifetime.Causal

abbrev Counts (Lane : Type u) := Lane → Nat

/-- Occurrences are zero based. Prefix length one contains occurrence zero. -/
structure Occurrence (Lane : Type u) where
  lane : Lane
  index : Nat
  deriving DecidableEq, Repr

structure Dependency (Lane : Type u) where
  event : Occurrence Lane
  requires : Occurrence Lane
  deriving DecidableEq, Repr

variable {Lane : Type u}

def Below (x y : Counts Lane) : Prop := ∀ i, x i ≤ y i

def Consistent (edges : List (Dependency Lane)) (x : Counts Lane) : Prop :=
  ∀ d ∈ edges, d.event.index < x d.event.lane → d.requires.index < x d.requires.lane

def Valid (edges : List (Dependency Lane)) (limit x : Counts Lane) : Prop :=
  Below x limit ∧ Consistent edges x

private def bottom : Counts Lane := fun _ => 0

private def join (x y : Counts Lane) : Counts Lane := fun b => max (x b) (y b)

private theorem lt_join (n a b : Nat) : n < max a b ↔ n < a ∨ n < b := by omega

private theorem le_join (n a b : Nat) : n ≤ max a b ↔ n ≤ a ∨ n ≤ b := by omega

private theorem join_consistent {edges : List (Dependency Lane)} {x y : Counts Lane}
    (hx : Consistent edges x) (hy : Consistent edges y) : Consistent edges (join x y) := by
  intro d member seen
  simp only [join, lt_join] at seen ⊢
  exact seen.elim (fun h => Or.inl (hx d member h)) (fun h => Or.inr (hy d member h))

variable [DecidableEq Lane]

private def single (b : Lane) (n : Nat) : Counts Lane := fun i => if i = b then n else 0

private theorem single_below {b : Lane} {n : Nat} {y : Counts Lane} (h : n ≤ y b) :
    Below (single b n) y := by
  intro i
  by_cases eq : i = b <;> simp [single, eq, h]

private def enabled (x : Counts Lane) (d : Dependency Lane) : Bool :=
  decide (d.event.index < x d.event.lane)

private def includePrior (x : Counts Lane) (d : Dependency Lane) : Counts Lane :=
  join x (single d.requires.lane (d.requires.index + 1))

/-- Each enabled implication is consumed once. Its conclusion persists as counts grow. -/
private def saturate : Nat → List (Dependency Lane) → Counts Lane → Counts Lane
  | 0, _, x => x
  | fuel + 1, todo, x =>
    match todo.find? (enabled x) with
    | none => x
    | some d => saturate fuel (todo.erase d) (includePrior x d)

private theorem saturate_spec (fuel : Nat) (todo : List (Dependency Lane)) (x : Counts Lane)
    (enough : todo.length ≤ fuel) :
    Below x (saturate fuel todo x) ∧ Consistent todo (saturate fuel todo x) ∧
    ∀ y, Below x y → Consistent todo y → Below (saturate fuel todo x) y := by
  induction fuel generalizing todo x with
  | zero =>
    have empty : todo = [] := List.length_eq_zero_iff.mp (by omega)
    subst todo
    simp [saturate, Below, Consistent]
  | succ fuel ih =>
    cases found : todo.find? (enabled x) with
    | none =>
      simp only [saturate, found]
      refine ⟨fun _ => Nat.le_refl _, ?_, fun _ xy _ => xy⟩
      intro d member seen
      exact False.elim ((List.find?_eq_none.mp found d member)
        (by simpa [enabled] using seen))
    | some d =>
      have member := List.mem_of_find?_eq_some found
      have trigger : d.event.index < x d.event.lane := by
        simpa [enabled] using List.find?_some found
      have shorter : (todo.erase d).length ≤ fuel := by
        rw [List.length_erase_of_mem member]
        have := List.length_pos_of_mem member
        omega
      obtain ⟨grows, closed, least⟩ := ih (todo.erase d) (includePrior x d) shorter
      simp only [saturate, found]
      refine ⟨fun i => Nat.le_trans (Nat.le_max_left _ _) (grows i), ?_, ?_⟩
      · intro e mem seen
        by_cases same : e = d
        · subst e
          have h : d.requires.index + 1 ≤ includePrior x d d.requires.lane := by
            simp [includePrior, join, single]
            exact Nat.le_max_right _ _
          exact Nat.le_trans h (grows _)
        · exact closed e ((List.mem_erase_of_ne same).2 mem) seen
      · intro y xy ok
        apply least y
        · have prior := ok d member (Nat.lt_of_lt_of_le trigger (xy _))
          intro i
          exact Nat.max_le.mpr ⟨xy i, single_below (Nat.succ_le_of_lt prior) i⟩
        · exact fun e mem => ok e (List.mem_of_mem_erase mem)

def close (edges : List (Dependency Lane)) (x : Counts Lane) : Counts Lane :=
  saturate edges.length edges x

/-- Executable least consistent cut above any supplied prefix facts. -/
theorem close_spec (edges : List (Dependency Lane)) (x : Counts Lane) :
    Below x (close edges x) ∧ Consistent edges (close edges x) ∧
    ∀ y, Below x y → Consistent edges y → Below (close edges x) y :=
  saturate_spec _ _ _ (Nat.le_refl _)

/-- Vector timestamp derived from the declared edges for one prefix observation. -/
def stamp (edges : List (Dependency Lane)) (b : Lane) (n : Nat) : Counts Lane :=
  close edges (single b n)

/-- Causal evidence supplied by the given lane reads. -/
def evidence (edges : List (Dependency Lane)) (x : Counts Lane) : List Lane → Counts Lane
  | [] => bottom
  | b :: bs => join (stamp edges b (x b)) (evidence edges x bs)

theorem evidence_consistent (edges : List (Dependency Lane)) (x : Counts Lane) (bs : List Lane) :
    Consistent edges (evidence edges x bs) := by
  induction bs with
  | nil => simp [evidence, bottom, Consistent]
  | cons b bs ih => exact join_consistent (close_spec edges _).2.1 ih

theorem evidence_least {edges : List (Dependency Lane)} {x y : Counts Lane}
    (ok : Consistent edges y) (bs : List Lane) (observed : ∀ b ∈ bs, x b ≤ y b) :
    Below (evidence edges x bs) y := by
  induction bs with
  | nil => exact fun _ => Nat.zero_le _
  | cons b bs ih =>
    have first := (close_spec edges (single b (x b))).2.2 y
      (single_below (observed b List.mem_cons_self)) ok
    have rest := ih (fun i member => observed i (List.mem_cons_of_mem _ member))
    exact fun i => Nat.max_le.mpr ⟨first i, rest i⟩

theorem evidence_contains (edges : List (Dependency Lane)) (x : Counts Lane) (bs : List Lane) :
    ∀ b ∈ bs, x b ≤ evidence edges x bs b := by
  intro b member
  induction bs with
  | nil => simp at member
  | cons i tail ih =>
    rcases List.mem_cons.mp member with eq | rest
    · subst i
      have h := (close_spec edges (single b (x b))).1 b
      exact Nat.le_trans (by simpa [single, stamp] using h) (Nat.le_max_left _ _)
    · apply Nat.le_trans _ (Nat.le_max_right _ _)
      exact ih rest

theorem evidence_agrees {edges : List (Dependency Lane)} {x : Counts Lane}
    (ok : Consistent edges x) (bs : List Lane) : ∀ b ∈ bs, evidence edges x bs b = x b :=
  fun b member => Nat.le_antisymm (evidence_least ok bs (fun _ _ => Nat.le_refl _) b)
    (evidence_contains edges x bs b member)

/-- Which positive thresholds are witnessed by at least one of the observed pasts. -/
theorem evidence_covers (edges : List (Dependency Lane)) (x : Counts Lane)
    (probes : List Lane) (rows : List (Lane × Nat)) :
    releaseReady (some rows) (evidence edges x probes) = true ↔
      ∀ i n, (i,n) ∈ rows → 0 < n → ∃ b ∈ probes, n ≤ stamp edges b (x b) i := by
  rw [releaseReady_rows]
  have point (i : Lane) (n : Nat) (pos : 0 < n) :
      n ≤ evidence edges x probes i ↔ ∃ b ∈ probes, n ≤ stamp edges b (x b) i := by
    induction probes with
    | nil => simp [evidence, bottom]; omega
    | cons b bs ih => simp [evidence, join, le_join, ih]
  constructor
  · exact fun h i n member pos => (point i n pos).1 (h i n member)
  · intro h i n member
    cases n with
    | zero => exact Nat.zero_le _
    | succ k => exact (point i _ (by omega)).2 (h i _ member (by omega))

end Koto.Lifetime.Causal
