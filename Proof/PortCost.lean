import Proof.PortProgress
import Proof.PortStorage

/-! Operation counts for ranked protocols on a shared owner trace.
    Inspect the instruction selected by each representation separately. -/
namespace Koto.Port.Cost

open Target (Layout)

def admissions : Event → List Lifetime.Key
  | .host (.admit key) => [key]
  | _ => []

theorem inventory_step (h : advance loans c e = some d) :
    d.ledger.issued = admissions e ++ c.ledger.issued := by
  cases e with
  | move =>
    simp [advance] at h
    rw [← h.2]; rfl
  | poll w ok v =>
    cases ok with
    | false => rw [pending _ _ _ _ _ h]; rfl
    | true =>
      simp [advance] at h
      cases atOp : c.rest with
      | nil => simp [poll,atOp] at h
      | cons => exact (Progress.consumed atOp h.2).2.2.1
  | host ev =>
    cases ev <;> simp [advance,bind,Option.bind_eq_some_iff] at h
    case' admit => replace h := h.2
    all_goals
      obtain ⟨_,a,rfl⟩ := h
      cases Lifetime.advance_iff.mp a
      rfl

theorem inventory (h : run loans c es = some d) :
    d.ledger.issued = (es.flatMap admissions).reverse ++ c.ledger.issued := by
  induction es generalizing c with
  | nil => cases h; rfl
  | cons e es ih =>
    obtain ⟨_,step,tail⟩ := Option.bind_eq_some_iff.mp h
    rw [ih tail, inventory_step step]
    cases e with
    | move | poll => simp [admissions]
    | host ev => cases ev <;> simp [admissions]

abbrev Price := Op → Reply → Nat

/-- A valid poll always has a selected instruction. A rejected trace
    has no cost certificate. -/
def meter (rest : M → List Op) (step : M → Reply → Option M) (bill : Price) :
    M → List Reply → Option Nat
  | _, [] => some 0
  | m, r :: rs => do
    let op :: _ := rest m | none
    let next ← step m r
    let cost ← meter rest step bill next rs
    return bill op r + cost

theorem same {l : Layout} (related : l.Represents d m) (bill : Price) (rs : List Reply) :
    meter Direct.rest invoke bill d rs = meter Layout.Machine.rest l.step bill m rs := by
  induction rs generalizing d m with
  | nil => rfl
  | cons r rs ih =>
    rw [meter, meter, related.rest]
    have paired := Layout.step_exact related r
    cases ops : d.rest with
    | nil => rfl
    | cons op tail =>
      generalize invoke d r = x, l.step m r = y at *
      cases paired with
      | none => rfl
      | some h => simp [ih h]

theorem charged (h : execute d rs = some final) (bill : Price) :
    ∃ n, meter Direct.rest invoke bill d rs = some n := by
  induction rs generalizing d with
  | nil => exact ⟨0,rfl⟩
  | cons r rs ih =>
    obtain ⟨_,step,more⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨n,eq⟩ := ih more
    cases ops : d.rest with
    | nil => simp [invoke,ops] at step
    | cons => simp [meter,ops,step,eq]

structure Tariff where
  poll : Price
  owner : Event → Nat
  key : Nat

def total (t : Tariff) (es : List Event) (ks : List Lifetime.Key) (polls : Nat) :=
  polls + (es.map t.owner).sum + t.key * ks.length

/-- Any operation and reply may have its own price, including unsuccessful
    attempts. The owner is charged separately for each event and for the
    complete issued set, even after every borrowed byte has settled. -/
theorem equal {l : Layout} {p : Interface} (ok : l.valid p.code)
    (h : run loans (start p) es = some d) :
    ∃ m, l.play (l.initial p) (attempts es) = some m ∧ l.Represents (erase d) m ∧
      execute (erase (start p)) (attempts es) = some (erase d) ∧
      d.ledger.issued = (es.flatMap admissions).reverse ∧
      ∀ t : Tariff, ∃ cost,
        (meter Direct.rest invoke t.poll (erase (start p)) (attempts es)).map
          (total t es d.ledger.issued) = some cost ∧
        (meter Layout.Machine.rest l.step t.poll (l.initial p) (attempts es)).map
          (total t es (es.flatMap admissions).reverse) = some cost := by
  obtain ⟨m,play,rep⟩ := Layout.replay ok h
  have retained : d.ledger.issued = (es.flatMap admissions).reverse := by
    simpa [start] using inventory h
  refine ⟨m,play,rep,direct h,retained,?_⟩
  intro t
  have init : l.Represents (erase (start p)) (l.initial p) :=
    ⟨rfl,rfl,List.length_replicate,(Bool.and_eq_true_iff.mp ok).1,fun _ h => (Nat.not_lt_zero _ h).elim⟩
  obtain ⟨n,pay⟩ := charged (direct h) t.poll
  rw [← same init, pay, retained]
  exact ⟨_,rfl,rfl⟩

end Koto.Port.Cost
