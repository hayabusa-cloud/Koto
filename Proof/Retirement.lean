import Proof.Lifetime

/-! Exact release order for finite request traces beginning with an empty ledger. -/

namespace Koto.Lifetime

open Sequence (Resource)

/-- The same executable ledger used by the single-trace checker. -/
def Accepted (loans : Loans) (word : List Event) : Prop :=
  ∃ last, execute loans {} word = some last

/-- The conditions an event can check using only its own full key or retirement name. -/
def LocalGuard (past : List Event) : Event → Prop
  | .admit q => .admit q ∉ past
  | .result q | .cancel q | .cqe q _ => .admit q ∈ past ∧ .cqe q false ∉ past
  | .release r => .release r ∉ past

def LocallyOrdered (word : List Event) : Prop :=
  ∀ past e rest, word = past ++ e :: rest → LocalGuard past e

/-- The book of borrowers is the entire finite word, including future admissions. -/
def TerminalsBefore (loans : Loans) (word : List Event) : Prop :=
  ∀ past r rest, word = past ++ .release r :: rest →
    ∀ q, .admit q ∈ word → r ∈ loans q → .cqe q false ∈ past

private structure History (s : State) (past : List Event) : Prop where
  issued : ∀ q, q ∈ s.issued ↔ .admit q ∈ past
  pending : ∀ q, q ∈ s.live ↔ .admit q ∈ past ∧ .cqe q false ∉ past
  ended : ∀ q, .cqe q false ∈ past → .admit q ∈ past
  retired : ∀ r, r ∈ s.retired ↔ .release r ∈ past

private theorem emptyHistory : History {} [] := by
  constructor <;> simp

private theorem History.next {s t past e} {loans : Loans}
    (h : History s past) (step : Step loans s e t) : History t (past ++ [e]) := by
  obtain ⟨hi, hp, he, hr⟩ := h
  cases step with
  | @admit q _ fresh _ =>
    have noEnd : Event.cqe q false ∉ past := fun ended => fresh ((hi q).2 (he q ended))
    constructor <;> intro k <;> simp [hi, hp, hr] <;> grind
  | result pending =>
    constructor <;> intro k <;> simp [hi, hp, hr] <;> grind
  | cancel pending =>
    constructor <;> intro k <;> simp [hi, hp, hr] <;> grind
  | @cqe q _ more pending =>
    have admitted := ((hp q).1 pending).1
    cases more <;> constructor <;> intro k <;>
      simp [State.complete, hi, hp, hr, List.mem_filter] <;> grind
  | release _ _ =>
    constructor <;> intro k <;> simp [hi, hp, hr] <;> grind

private theorem History.run {loans s t past word} (h : History s past)
    (run : Run loans s word t) : History t (past ++ word) := by
  induction run generalizing past with
  | nil => simpa using h
  | cons step _ ih => simpa [List.append_assoc] using ih (h.next step)

private theorem Run.splitAtEvent {loans s t past e rest}
    (run : Run loans s (past ++ e :: rest) t) :
    ∃ first next, Run loans s past first ∧ Step loans first e next ∧ Run loans next rest t := by
  induction past generalizing s with
  | nil =>
    cases run with
    | cons step tail => exact ⟨_, _, .nil, step, tail⟩
  | cons head past ih =>
    cases run with
    | cons step tail =>
      obtain ⟨first, next, pre, atEvent, post⟩ := ih tail
      exact ⟨first, next, .cons step pre, atEvent, post⟩

private theorem Step.retired_mono {loans s t e r} (step : Step loans s e t)
    (retired : r ∈ s.retired) : r ∈ t.retired := by
  cases step with
  | release => exact List.mem_cons_of_mem _ retired
  | _ => exact retired

private theorem Run.noLaterBorrow {loans s t word q r} (run : Run loans s word t)
    (retired : r ∈ s.retired) (loan : r ∈ loans q) : Event.admit q ∉ word := by
  induction run with
  | nil => simp
  | cons step _ ih =>
    intro member
    rcases List.mem_cons.mp member with eq | later
    · subst_vars
      cases step with
      | admit _ available => exact available r loan retired
    · exact ih (step.retired_mono retired) later

private theorem Step.localGuard {loans s t e past}
    (h : History s past) (step : Step loans s e t) : LocalGuard past e := by
  cases step with
  | admit fresh _ => exact fun seen => fresh ((h.issued _).2 seen)
  | result pending | cancel pending | cqe pending => exact (h.pending _).1 pending
  | release _ fresh => exact fun seen => fresh ((h.retired _).2 seen)

private theorem Run.order {loans word last} (run : Run loans {} word last) :
    LocallyOrdered word ∧ TerminalsBefore loans word := by
  constructor
  · intro past e rest eq
    obtain ⟨_, _, before, step, _⟩ := (eq ▸ run).splitAtEvent
    exact step.localGuard (by simpa using emptyHistory.run before)
  · intro past r rest eq q member loan
    subst word
    obtain ⟨first, _, before, step, after⟩ := run.splitAtEvent
    have h : History first past := by simpa using emptyHistory.run before
    cases step with
    | release clear _ =>
      rcases List.mem_append.mp member with early | late
      · by_cases ended : Event.cqe q false ∈ past
        · exact ended
        · exact False.elim (clear q ((h.pending q).2 ⟨early, ended⟩) loan)
      · have tail : Event.admit q ∈ rest := by simpa using late
        exact False.elim (after.noLaterBorrow List.mem_cons_self loan tail)

private theorem runOfOrder {loans word} (localOrder : LocallyOrdered word)
    (fences : TerminalsBefore loans word) {past rest s}
    (split : word = past ++ rest) (h : History s past) :
    ∃ last, Run loans s rest last := by
  induction rest generalizing past s with
  | nil => exact ⟨s, .nil⟩
  | cons e rest ih =>
    have guard := localOrder past e rest split
    obtain ⟨next, step⟩ : ∃ next, Step loans s e next := by
      cases e with
      | admit q =>
        refine ⟨_, .admit (fun used => guard ((h.issued q).1 used)) ?_⟩
        intro r loan retired
        obtain ⟨a, b, atRelease⟩ := List.append_of_mem ((h.retired r).1 retired)
        have old := fences a r (b ++ .admit q :: rest)
          (by simp [split, atRelease]) q (by simp [split]) loan
        exact guard (h.ended q (atRelease ▸ List.mem_append_left _ old))
      | result q => exact ⟨_, .result ((h.pending q).2 guard)⟩
      | cancel q => exact ⟨_, .cancel ((h.pending q).2 guard)⟩
      | cqe q more => exact ⟨_, .cqe ((h.pending q).2 guard)⟩
      | release r =>
        refine ⟨_, .release ?_ (fun retired => guard ((h.retired r).1 retired))⟩
        intro q pending loan
        obtain ⟨admitted, missing⟩ := (h.pending q).1 pending
        exact missing (fences past r rest split q (split ▸ List.mem_append_left _ admitted) loan)
    obtain ⟨last, tail⟩ := ih (past := past ++ [e]) (by simpa using split) (h.next step)
    exact ⟨last, .cons step tail⟩

/-- A schedule is accepted exactly when request events are locally well-ordered
and every borrower has already terminated at the release of its resource. -/
theorem accepted_iff_order (loans : Loans) (word : List Event) :
    Accepted loans word ↔ LocallyOrdered word ∧ TerminalsBefore loans word := by
  constructor
  · rintro ⟨last, ran⟩
    exact (execute_iff.mp ran).order
  · rintro ⟨localOrder, fences⟩
    obtain ⟨last, run⟩ := runOfOrder localOrder fences (past := []) (rest := word)
      (by simp) emptyHistory
    exact ⟨last, execute_iff.mpr run⟩

end Koto.Lifetime
