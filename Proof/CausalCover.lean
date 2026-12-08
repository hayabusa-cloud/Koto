import Proof.CausalChoice

/-! Encode a finite family of sets using ordinary one-event prerequisite lanes. -/

namespace Koto.Lifetime.Causal.Cover

variable {Item Report : Type} [DecidableEq Item] [DecidableEq Report]

private def link (s : Report) (a : Item) : Dependency (Sum Item Report) :=
  ⟨⟨.inr s, 0⟩, ⟨.inl a, 0⟩⟩

def dependencies (reports : List Report) (members : Report → List Item) :=
  reports.flatMap fun s => (members s).map (link s)

def obligations (items : List Item) : List (Sum Item Report × Nat) :=
  items.map (fun a => (.inl a, 1))

def full : Counts (Sum Item Report) := fun _ => 1

omit [DecidableEq Item] [DecidableEq Report] in
private theorem full_valid (reports : List Report) (members : Report → List Item) :
    Valid (dependencies reports members) full full := by
  refine ⟨fun _ => Nat.le_refl _, ?_⟩
  intro d member
  simp only [dependencies, List.mem_flatMap, List.mem_map] at member
  obtain ⟨s, _, a, _, rfl⟩ := member
  simp [link, full]

/-- Every subset in a set-cover instance becomes one report lane. At the
full cut its successful report reads are exactly the set covers. -/
theorem report_reads_iff_set_cover (items : List Item) (reports : List Report)
    (members : Report → List Item) (picked : List Report) (listed : picked ⊆ reports) :
    (∃ test : CounterTest (Sum Item Report),
      (∀ y, Valid (dependencies reports members) full y →
        test.eval y = releaseReady (some (obligations items)) y) ∧
      test.eval full = true ∧ test.reads full = picked.map Sum.inr) ↔
      ∀ a ∈ items, ∃ s ∈ picked, a ∈ members s := by
  have valid := full_valid reports members
  rw [attainable_reads_iff valid, certificate_iff valid]
  constructor
  · intro all a member
    apply Classical.byContradiction
    intro missing
    let without : Counts (Sum Item Report) := fun
      | .inl b => if b = a then 0 else 1
      | .inr s => if a ∈ members s then 0 else 1
    have ok : Valid (dependencies reports members) full without := by
      constructor
      · intro i
        cases i <;> simp only [without, full] <;> split <;> decide
      · intro d mem
        simp only [dependencies, List.mem_flatMap, List.mem_map] at mem
        obtain ⟨s, _, b, given, rfl⟩ := mem
        by_cases eq : b = a
        · subst b
          simp [link, without, given]
        · simp [link, without, eq]
    have same : ∀ b ∈ picked.map Sum.inr, without b = full b := by
      intro b mem
      obtain ⟨s, inPick, rfl⟩ := List.mem_map.mp mem
      have absent : a ∉ members s := fun ha => missing ⟨s, inPick, ha⟩
      simp [without, full, absent]
    have ready := (releaseReady_rows _ without).1 (all without ok same)
    have row : (Sum.inl a,1) ∈ obligations (Report := Report) items := List.mem_map_of_mem member
    have impossible := ready _ _ row
    simp [without] at impossible
  · intro cover y ok same
    apply (releaseReady_rows _ y).2
    intro i n mem
    obtain ⟨a, inItems, eq⟩ := List.mem_map.mp mem
    cases eq
    obtain ⟨s, inPick, contains⟩ := cover a inItems
    have edge : link s a ∈ dependencies reports members :=
      List.mem_flatMap.mpr ⟨s, listed inPick, List.mem_map_of_mem contains⟩
    have seen := same (Sum.inr s) (List.mem_map_of_mem inPick)
    exact ok.2 _ edge (by simp [link, seen, full])

end Koto.Lifetime.Causal.Cover
