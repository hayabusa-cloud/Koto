import Proof.Audit

/-! An executable reference construction for the two instruction bounds.
    Enumerate residual programs here. The production compiler interns
    instructions directly and checks the resulting table independently. -/
namespace Koto.Examples.Layout
open Branch (Code Program Instruction Represents)
open EndpointBehavior (normal observe)
open EndpointImage (addresses covers)

private def visits : Program → List Program
  | .pure v => [.pure v]
  | .seq a p => .seq a p :: visits p
  | .receive y n => .receive y n :: (visits y ++ visits n)

-- Keep the last occurrence so both arms can jump forward to a shared tail.
private def share : List Program → List Program
  | [] => []
  | p :: ps => if p ∈ ps then share ps else p :: share ps

private theorem keeps : q ∈ share ps ↔ q ∈ ps := by
  induction ps with
  | nil => simp [share]
  | cons p ps ih =>
    by_cases h : p ∈ ps
    · simp only [share, ite_eq_left h, ih, List.mem_cons]
      exact ⟨Or.inr, fun h' => h'.elim (fun eq => eq.symm ▸ h) id⟩
    · simp [share, h, ih]

private theorem sharing (ps) : (share ps).Nodup := by
  induction ps with
  | nil => simp [share]
  | cons p ps ih =>
    by_cases h : p ∈ ps <;> simp [share, h, keeps, ih]

private theorem selfVisit (p) : p ∈ visits p := by cases p <;> simp [visits]

-- Assign entry zero explicitly. All other indices name distinct residuals.
private def states (p : Program) :=
  p :: (share (visits p)).filter (· != p)

private theorem membership : q ∈ states p ↔ q ∈ visits p := by
  by_cases h : q = p
  · subst q
    simp [states, selfVisit]
  · simp [states, keeps, h]

private theorem distinct (p) : (states p).Nodup := by
  apply List.nodup_cons.mpr
  exact ⟨by simp, List.Pairwise.filter _ (sharing _)⟩

private def row (s : List Program) : Program → Instruction
  | .pure v => .ret v
  | .seq a q => .action a (s.idxOf q)
  | .receive y n => .receive (s.idxOf y) (s.idxOf n)

def build (p : Program) : Code := (states p).map (row (states p))

private theorem fetch {s : List Program} (h : q ∈ s) : s[s.idxOf q]? = some q := by
  have lt := List.idxOf_lt_length_of_mem h
  exact List.getElem?_eq_some_iff.mpr ⟨lt, List.getElem_idxOf lt⟩

private theorem compileAt {s : List Program} (all : visits p ⊆ s) :
    let g := s.map (row s)
    Represents g (s.idxOf p) p ∧ addresses g (s.idxOf p) p = (visits p).map (fun q => s.idxOf q) := by
  have get (q) (h : visits q ⊆ s) : (s.map (row s))[s.idxOf q]? = some (row s q) := by
    rw [List.getElem?_map, fetch (h (selfVisit _))]
    rfl
  induction p with
  | pure v => exact ⟨.pure (get _ all), rfl⟩
  | seq a p ih =>
    obtain ⟨rep, seen⟩ := ih (fun _ h => all (List.mem_cons_of_mem _ h))
    exact ⟨.seq (get _ all) rep, by simp [addresses, get _ all, row, seen, visits]⟩
  | receive y n hy hn =>
    obtain ⟨a, left⟩ := hy (fun _ h => all (List.mem_cons_of_mem _ (List.mem_append_left _ h)))
    obtain ⟨b, right⟩ := hn (fun _ h => all (List.mem_cons_of_mem _ (List.mem_append_right _ h)))
    exact ⟨.receive (get _ all) a b, by simp [addresses, get _ all, row, left, right, visits]⟩

private theorem atEntry (p) :
    Represents (build p) 0 p ∧ addresses (build p) 0 p = (visits p).map (fun q => (states p).idxOf q) := by
  have h := compileAt (p := p) (s := states p) (fun _ => membership.mpr)
  have zero : (states p).idxOf p = 0 := List.idxOf_cons_self
  simpa only [build, zero] using h

theorem represented (p) : Represents (build p) 0 p := (atEntry p).1

theorem covered (p) : covers (build p) p = true := by
  apply EndpointImage.covers_iff.mpr
  intro i hi
  simp only [build, List.length_map] at hi
  rw [(atEntry p).2]
  exact List.mem_map.mpr ⟨(states p)[i], membership.mp (List.getElem_mem hi),
    (distinct p).idxOf_getElem i hi⟩

theorem behavior (p : Program) (bits) : observe (normal p) bits = observe p bits := by
  induction bits generalizing p with
  | nil => exact EndpointBehavior.frontier_normal p
  | cons b bs ih =>
    simp only [observe, EndpointBehavior.next_normal, ih]

/-- Both tables can be installed with the original resource and session
    contract. The second table runs the normalized syntax. -/
theorem install {p : Program} {s : Sequence.State}
    (check : Branch.check p s = some out) (fits : Installed.fits slots s.owned) :
    Installed.Ready slots (build p) 0 (Installed.start p s) out ∧
    Installed.Ready slots (build (normal p)) 0 (Installed.start (normal p) s) out := by
  have normalizedCheck : Branch.check (normal p) s = some out := by
    simpa only [Branch.check, EndpointBehavior.infer_normal] using check
  exact ⟨⟨check,fits,represented _⟩,⟨normalizedCheck,fits,represented _⟩⟩

-- For necessity, read a residual back from each instruction. This inverse
-- only occurs in proofs. The executable construction uses no choice.
private noncomputable def residual (g : Code) (i : Nat) : Program := open Classical in
  if h : ∃ p, Represents g i p then h.choose else .pure .unit

private theorem residual_eq (rep : Represents g i p) : residual g i = p := by
  have h : ∃ p, Represents g i p := ⟨_,rep⟩
  simp only [residual, dite_eq_left h]
  exact EndpointReplacement.unique_residual h.choose_spec rep

private noncomputable def read (g : Code) : Instruction → Program
  | .ret v => .pure v
  | .action a k => .seq a (residual g k)
  | .receive y n => .receive (residual g y) (residual g n)

private theorem present (rep : Represents g i p) : p ∈ g.map (read g) := by
  apply List.mem_map.mpr
  cases rep with
  | pure fetch => exact ⟨_,List.mem_of_getElem? fetch,rfl⟩
  | seq fetch rest => exact ⟨_,List.mem_of_getElem? fetch,by rw [read,residual_eq rest]⟩
  | receive fetch y n =>
    exact ⟨_,List.mem_of_getElem? fetch,by rw [read,residual_eq y,residual_eq n]⟩

private theorem decoded (rep : Represents g i p) : visits p ⊆ g.map (read g) := by
  induction rep with
  | pure fetch =>
    simpa [visits] using present (Represents.pure fetch)
  | seq fetch rep ih =>
    simpa [visits] using And.intro (present (Represents.seq fetch rep)) ih
  | receive fetch l r hl hr =>
    simpa [visits] using And.intro (present (Represents.receive fetch l r)) (And.intro hl hr)

private theorem visits_normal (p : Program) : visits (normal p) ⊆ (visits p).map normal := by
  induction p with
  | pure => simp [visits, normal]
  | seq a p ih =>
    rw [normal, visits, visits, List.map_cons]
    exact List.cons_subset_cons _ ih
  | receive y n hy hn =>
    simp only [visits, List.map_cons, normal, EndpointBehavior.choose, List.map_append]
    split
    · rw [visits]
      exact List.cons_subset_cons _ (fun _ h => List.mem_append_left _ (hy h))
    · rw [visits]
      apply List.cons_subset_cons
      intro q h
      exact List.mem_append.mpr ((List.mem_append.mp h).imp (fun l => hy l) (fun r => hn r))

private theorem read_offer (g : Code) (i : Instruction) :
    normal (read g (SharedReceive.discardEqual i)) = normal (read g i) := by
  cases i with
  | ret | action => rfl
  | receive y n =>
    by_cases eq : y = n
    · subst n
      simp [SharedReceive.discardEqual, read, normal, EndpointBehavior.choose]
    · simp [SharedReceive.discardEqual, eq]

private theorem share_length (xs) : (share xs).length ≤ xs.length ∧
    ((share xs).length = xs.length → xs.Nodup) := by
  induction xs with
  | nil => simp [share]
  | cons x xs ih =>
    by_cases h : x ∈ xs
    · simp only [share, ite_eq_left h, List.length_cons]
      exact ⟨by omega,fun _ => by omega⟩
    · simpa [share, h] using ih

-- Any decoding that reaches every needed residual gives a lower bound.
-- A tight bound leaves no space for two equal rows.
private theorem count {g : Code} (f : Instruction → Program) (sub : visits p ⊆ g.map f) :
    (build p).length ≤ g.length ∧ (g.length ≤ (build p).length → g.Nodup) := by
  have sub' : states p ⊆ share (g.map f) := fun _ h => keeps.mpr (sub (membership.mp h))
  have le := (distinct p).length_le_of_subset sub'
  obtain ⟨bound,full⟩ := share_length (g.map f)
  simp only [build, List.length_map]
  simp only [List.length_map] at bound
  refine ⟨Nat.le_trans le bound, fun cost => ?_⟩
  have eq : (share (g.map f)).length = (g.map f).length := by rw [List.length_map]; omega
  exact (List.pairwise_map.mp (full eq)).imp (fun ne clash => ne (congrArg f clash))

private theorem countOffers (rep : Represents g i p) :
    (build (normal p)).length ≤ g.length ∧
      (g.length ≤ (build (normal p)).length → (g.map SharedReceive.discardEqual).Nodup) := by
  have sub : visits (normal p) ⊆ (g.map SharedReceive.discardEqual).map (normal ∘ read g) := by
    intro q h
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp (visits_normal p h)
    obtain ⟨op,hop,rfl⟩ := List.mem_map.mp (decoded rep hu)
    exact List.mem_map.mpr ⟨_, List.mem_map_of_mem hop, read_offer g op⟩
  simpa only [List.length_map] using count _ sub

/-- Every covered implementation of this program has exactly one map
    preserving all histories into the constructed minimum. -/
theorem exact_minimum (p) : LayoutMap.Quotient (build p) p :=
  LayoutMap.quotient (represented p) (covered p) ((count _ (decoded (represented p))).2 (Nat.le_refl _))

/-- The comparison may start at any address and use different syntax. -/
theorem behavioral_minimum (p : Program) (rep : Represents other entry q)
    (same : ∀ bits, observe p bits = observe q bits) : (build (normal p)).length ≤ other.length := by
  rw [EndpointBehavior.normal_iff_tests.mpr same]
  exact (countOffers rep).1

/-- On covered representations the two row tests are also necessary.
    A failed test witnesses a strictly shorter table in the corresponding class. -/
theorem exact_iff (rep : Represents g 0 p) (all : covers g p = true) :
    g.length = (build p).length ↔ g.Nodup := by
  constructor
  · exact fun eq => (count _ (decoded rep)).2 (Nat.le_of_eq eq)
  · intro sep
    exact Nat.le_antisymm
      (LayoutMap.quotient rep all sep (represented p) (covered p)).1
      (exact_minimum p rep all).1

theorem behavioral_iff (rep : Represents g 0 p) (all : covers g p = true) :
    g.length = (build (normal p)).length ↔ (g.map SharedReceive.discardEqual).Nodup := by
  constructor
  · exact fun eq => (countOffers rep).2 (Nat.le_of_eq eq)
  · intro sep
    exact Nat.le_antisymm
      (GraphMinimum.minimum rep (EndpointImage.covers_iff.mp all) sep
        (represented _) (fun bits => (behavior _ bits).symm))
      (behavioral_minimum p rep (fun _ => rfl))

/-- For the freely responding host model the bound applies to preservation
    of every finite event recording, including a nonempty initial ledger. -/
theorem recording_minimum (check : Branch.check p s = some out)
    (fresh : EndpointBehavior.Fresh s life) (loans : Lifetime.Loans) :
    HandlerCut.Equivalent loans s life p (normal p) ∧
    ∀ {g entry q}, Represents g entry q → HandlerCut.Equivalent loans s life p q →
      (build (normal p)).length ≤ g.length := by
  obtain ⟨wf,typed⟩ := Branch.check_iff.mp check
  have recordings := fun {q} => EndpointBehavior.physical_iff (loans := loans) (q := q) typed wf fresh
  refine ⟨recordings.mpr (EndpointBehavior.normal_iff_tests.mpr (fun bits => (behavior p bits).symm)), ?_⟩
  intro g entry q rep same
  exact behavioral_minimum p rep (EndpointBehavior.normal_iff_tests.mp (recordings.mp same))

#koto_audit represented
#koto_audit covered
#koto_audit exact_minimum
#koto_audit behavioral_minimum
#koto_audit install
#koto_audit recording_minimum
#koto_audit exact_iff
#koto_audit behavioral_iff

-- Deliver a vote and close. Both sends lead to a single close.
private def vote : Program := .receive (.seq (.send (.bool true)) (.seq .close (.pure .unit)))
    (.seq (.send (.bool false)) (.seq .close (.pure .unit)))

example : build vote = [.receive 1 2, .action (.send (.bool true)) 3,
    .action (.send (.bool false)) 3, .action .close 4, .ret .unit] := by decide

private def history (b : Bool) : List (Sequence.Action × Bool) :=
  [(.recv .bool, b), (.send (.bool b), false)]

-- The reverse move may choose either equivalent close. It cannot
-- reconstruct both original addresses from the shared position.
theorem no_inverse : ¬ ∃ f, LayoutMap.checks (build vote) (Installed.layout vote 0) f = true := by
  rw [LayoutMap.factor_iff (represented vote)
    (Branch.matchCode_sound (Installed.layout_checked vote)) (covered vote)]
  intro h
  have collision := h (x := history true) (y := history false) (i := 3) (by decide) (by decide)
  exact (by decide : BehavioralRelocation.follow (Installed.layout vote 0) 0 (history true) ≠
    BehavioralRelocation.follow (Installed.layout vote 0) 0 (history false)) collision

#koto_audit no_inverse

-- A discarded reply and an unused bound reply differ in source shape.
private def mixed : Program :=
  let finish := Program.seq .close (.pure .unit)
  .receive (.seq (.recv .bool) finish) (.receive finish finish)

example : (build mixed).length = 5 ∧ (build (normal mixed)).length = 4 := by decide

end Koto.Examples.Layout
