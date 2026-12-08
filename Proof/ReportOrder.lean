import Proof.ResizeReports

namespace Koto.Link.Buffered.Resize.Reports

open Koto.Lifetime.Causal (Below)

/-- An enabled action can move to the front of a run that advances its
    actor. Every other participant sees the same local word. -/
private theorem pull_actor {cap} {s u t : Room n} (target : Run cap s z t)
    (first : Step cap s e u) (seen : 0 < (localWord e.actor z).length) :
    ∃ tail, Run cap u tail t ∧ ∀ i : Nat, localWord i (e :: tail) = localWord i z := by
  induction target generalizing e u with
  | nil => simp [localWord] at seen
  | @cons s a v z t take rest ih =>
    by_cases eq : a = e
    · subst a
      cases take.unique first
      exact ⟨z,rest,fun _ => rfl⟩
    · have law := commutes cap n
      have unseen : a.view e.actor = none := by
        rcases law.separate take first eq e.actor with h | h
        · exact h
        · simp [Turn.view] at h
      obtain ⟨v',across,left⟩ := law.diamond take first eq
      obtain ⟨tail,finish,words⟩ := ih across (by simpa [localWord,unseen] using seen)
      refine ⟨a :: tail,.cons left finish,?_⟩
      intro i
      have swap : localWord i (e :: a :: tail) = localWord i (a :: e :: tail) := by
        rcases law.separate take first eq i with h | h
        · cases k : e.view i <;> simp [localWord,h,k]
        · cases k : a.view i <;> simp [localWord,h,k]
      rw [swap]
      have next := words i
      cases k : a.view i <;> simpa [localWord,k] using next

/-- Two old executions from the same installation can be joined in this
    direction as soon as every actor's first count fits its second. -/
theorem advance_between {cap} {s u t : Room n} (first : Run cap s w u)
    (second : Run cap s z t) (base : Fin n → Nat)
    (before : Below (positions base w) (positions base z)) : ∃ tail, Run cap u tail t := by
  induction first generalizing z with
  | nil => exact ⟨z,second⟩
  | @cons s e v w u st rest ih =>
    have count := before ⟨e.actor, e.actor_lt st.legal⟩
    have seen : 0 < (localWord e.actor z).length := by
      have h : (localWord e.actor (e :: w)).length ≤ (localWord e.actor z).length :=
        Nat.le_of_add_le_add_left count
      have selfView : e.view e.actor = some e.port := by simp [Turn.view]
      have inc : (localWord e.actor (e :: w)).length = (localWord e.actor w).length + 1 := by
        simp [localWord,selfView]
      rw [inc] at h
      exact Nat.lt_of_lt_of_le (Nat.zero_lt_succ _) h
    obtain ⟨tail,more,words⟩ := pull_actor second st seen
    apply ih more
    intro i
    have bound := before i
    have eq := congrArg List.length (words i)
    cases k : e.view i <;> simp [positions,localWord,k] at bound eq ⊢ <;> omega

/-- A safe layout continues to fit and preserve behavior along the old execution. -/
theorem safe_later {old next} {s u : Room n} (run : Run old s w u) (fit : Fits old s.queues)
    (safe : Fits next s.queues ∧ SameBehavior old next s s) :
    Fits next u.queues ∧ SameBehavior old next u u := by
  have all := (capacity_iff s fit).mp safe
  apply (capacity_iff u (run_fits run fit)).mpr
  intro r
  refine ⟨?_,?_⟩
  · rintro v ⟨z,more⟩
    exact (all r).1 v ⟨w ++ z,run.append more⟩
  · rintro ⟨v,p,t,⟨z,more⟩,full,extra⟩
    exact (all r).2 ⟨v,p,t,⟨w ++ z,run.append more⟩,full,extra⟩

/-- At an actual complete vector of counts the reporting rule is exact
    for the remaining behavior of this particular installed room. -/
theorem observed_iff {old next} {s u : Room n} (run : Run old s w u) (fit : Fits old s.queues)
    (base : Fin n → Nat) :
    Authorized old next s base (positions base w) ↔ Fits next u.queues ∧ SameBehavior old next u u := by
  constructor
  · intro permit
    exact permit w u run (fun _ => Nat.le_refl _)
  · intro safe z t target seen
    obtain ⟨tail,more⟩ := advance_between run target base seen
    exact safe_later more (run_fits run fit) safe

def Passes (rows : List (Fin n → Nat)) (lower : Fin n → Nat) : Prop :=
  ∀ row ∈ rows, ¬ Below lower row

def Incomparable (rows : List (Fin n → Nat)) : Prop :=
  ∀ a ∈ rows, ∀ b ∈ rows, Below a b → a = b

/-- A compact guard retains actual receiver rows and dominates every row
    it discarded. Duplicate or subordinate rows have no effect on a report. -/
theorem compact_iff {old next} {initial : Network n} {s : Room n}
    (anchor : Run old ⟨initial,empty⟩ startWord s) (base lower : Fin n → Nat)
    (history : Fin n → List Turn) (ok : ∀ i : Fin n, checks old i s (history i) = true)
    (rows : List (Fin n → Nat))
    (retained : ∀ r ∈ rows, ∃ b, lastRisk old next base b s (history b) = some r)
    (cover : ∀ b r, lastRisk old next base b s (history b) = some r → ∃ t ∈ rows, Below r t) :
    Authorized old next s base lower ↔ Passes rows lower := by
  rw [authorization_iff anchor base lower history (fun i => checked_schedule (ok i))]
  constructor
  · intro clear r mem
    obtain ⟨b,found⟩ := retained r mem
    exact clear b r found
  · intro clear b r found seen
    obtain ⟨t,mem,above⟩ := cover b r found
    exact clear t mem (fun i => Nat.le_trans (seen i) (above i))

private theorem counterexample {rows : List (Fin n → Nat)} {lower} :
    ¬Passes rows lower ↔ ∃ r ∈ rows, Below lower r := by
  classical
  simp [Passes]

/-- Every exact list of threshold rows must contain each incomparable
    maximal counterexample. In particular the irredundant list is unique
    up to its order and any duplicate entries. -/
theorem necessary_rows {rows other : List (Fin n → Nat)} (apart : Incomparable rows)
    (same : ∀ x, Passes rows x ↔ Passes other x) : rows ⊆ other := by
  intro r mem
  have failure : ¬Passes rows r := fun pass => pass r mem (fun _ => Nat.le_refl _)
  obtain ⟨s,otherMem,rs⟩ := counterexample.mp (fun ok => failure ((same r).mpr ok))
  have failOther : ¬Passes other s := fun ok => ok s otherMem (fun _ => Nat.le_refl _)
  obtain ⟨t,own,st⟩ := counterexample.mp (fun ok => failOther ((same s).mp ok))
  cases apart r mem t own (fun i => Nat.le_trans (rs i) (st i))
  have eq : r = s := funext (fun i => Nat.le_antisymm (rs i) (st i))
  exact eq ▸ otherMem

/-- Reports outside the selected participants have supplied no lower bound.
    Each retained row must be crossed by at least one selected participant. -/
theorem reports_needed (rows : List (Fin n → Nat)) (readers : List (Fin n)) (now : Fin n → Nat) :
    Passes rows (fun i => if i ∈ readers then now i else 0) ↔
      ∀ r ∈ rows, ∃ i ∈ readers, r i < now i := by
  classical
  constructor
  · intro ok r mem
    apply Classical.byContradiction
    intro absent
    apply ok r mem
    intro i
    by_cases hit : i ∈ readers
    · simp only [hit,ite_true]
      exact Nat.le_of_not_gt (fun greater => absent ⟨i,hit,greater⟩)
    · simp [hit]
  · rintro hit r mem below
    obtain ⟨i,read,strict⟩ := hit r mem
    exact (Nat.not_lt_of_ge (by simpa [read] using below i)) strict

end Koto.Link.Buffered.Resize.Reports
