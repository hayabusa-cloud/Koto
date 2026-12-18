import NativeProgram
import ReceiptBridge
import TableModel

namespace Koto.Framed.Table
open Urex.Receipt

/-- The generated owner observes a receipt before trying to return it. -/
theorem guard_exact (done released : Bool) :
    waitFor.eval done released = !(done && released) := by
  cases done <;> cases released <;> decide

def attempt (ph : Phase) (done released : Bool) : Decision :=
  let decision := program.step ph done released
  if decision.observable && waitFor.eval done released then ⟨true,.pending,false⟩
  else decision

theorem attempt_eq : attempt = contract := by
  funext ph d r
  simp only [attempt, guard_exact]
  cases ph <;> cases d <;> cases r <;> rfl

/-- An admission can update one entry. On refusal neither array changes. -/
abbrev Inventory := Bool → Nat → Handle

structure Offer where
  retry : Bool
  index : Nat
  result : Option Handle

def save (before : Inventory) (e : Offer) : Inventory :=
  match e.result with
  | none => before
  | some h => fun b i =>
    if b = (if e.retry then retryBank else sendBank) ∧ i = e.index then h else before b i

def Other (e : Offer) : Prop := e.retry = true ∨ e.index ≠ 0 ∨ e.result = none

/-- Any accepted copy survives later admissions at distinct addresses,
    including a retry of the same logical send in the other bank. -/
theorem preserves_copy (before : Inventory) (retry : Bool) (index : Nat)
    (submitted : Handle) (es : List Offer)
    (other : ∀ e ∈ es, e.retry ≠ retry ∨ e.index ≠ index ∨ e.result = none) :
    es.foldl save (save before ⟨retry,index,some submitted⟩) retry index = submitted := by
  suffices ∀ old : Inventory, es.foldl save old retry index = old retry index by
    rw [this]
    cases retry <;> simp [save,sendBank,retryBank]
  induction es with
  | nil => intro old; rfl
  | cons e es ih =>
    intro old
    rw [List.foldl_cons, ih (fun a ha => other a (by simp [ha]))]
    rcases other e (by simp) with h | h | h
    · cases r : e.result <;> simp [save,r,Ne.symm h,retryBank,sendBank]
    · cases r : e.result <;> simp [save,r,Ne.symm h]
    · simp [save,h]

/-- Any number of retries, refusals or admissions at other indices can
    intervene before the award's named buffer reaches its release. -/
theorem preserves_original (before : Inventory) (submitted : Handle) (es : List Offer)
    (other : ∀ e ∈ es, Other e) :
    es.foldl save (save before ⟨false,0,some submitted⟩) releaseBank 0 = submitted := by
  apply preserves_copy before false 0 submitted es
  simpa [Other] using other

def commit (o : Observation) : Bool :=
  o.returned == .success && o.observed.any (fun x => x.error.isNone && x.written == 4)

/-- Physical retirement and successful delivery have different tests.
    A terminal short write returns the receipt but cannot commit release. -/
theorem outcomes (w : Heap) (h : Handle) :
    let o := observeWith contract h (matching w h)
    o.reclaim = (if o.returned = .success then some h else none) ∧
    (o.returned = .success ↔ CanReturn w h) ∧
    (commit o = true ↔ ∃ row, matching w h = some row ∧ row.phase = .receipt ∧
      row.result.done = true ∧ row.result.released = true ∧ row.result.error = none ∧
      row.result.written = 4) := by
  cases m : matching w h with
  | none => simp [CanReturn,m,observeWith,commit]
  | some row =>
    cases ph : row.phase <;> cases d : row.result.done <;> cases r : row.result.released <;>
      simp [CanReturn,m,observeWith,contract,commit,ph,d,r]

/-- Relate the reached address in the generated table to the actual array
    selected by its release method and the generation checked by urex. -/
theorem release (history : Port.run loans (Port.start Role0.endpoint) events = some c)
    (here : c.rest = .release payload :: rest)
    (before : Inventory) (submitted : Handle) (es : List Offer)
    (other : ∀ e ∈ es, Other e) (atSend : Shaped l entry)
    (read : lookupGo entry submitted = .ok (some row))
    (eligible : rejectRecord true (row.phase == phaseAtSend) = false) (atRelease : Shaped l w) :
    let h := es.foldl save (save before ⟨false,0,some submitted⟩) releaseBank 0
    row.phase = .sealed ∧
    Role0.nativeCalls[Role0.endpoint.code.length - c.rest.length]? = some (.release 0) ∧
    ∃ o, (lookupGo w h).map (observeWith attempt h) = .ok o ∧
      (o.reclaim = some submitted ↔ CanReturn w submitted) ∧
      (commit o = true ↔ ∃ old, matching w submitted = some old ∧ old.phase = .receipt ∧
        old.result.done = true ∧ old.result.released = true ∧ old.result.error = none ∧
        old.result.written = 4) ∧
      (commit o = false → Port.poll loans c (commit o) none = some c) ∧
      (∀ next, Port.poll loans c (commit o) none = some next → next ≠ c →
        o.reclaim = some submitted ∧ Lifetime.Clear loans c.ledger payload) := by
  dsimp only
  rw [preserves_original _ _ _ other, attempt_eq]
  obtain ⟨call,atCall,_,chosen⟩ := Role0.dispatch history here
  have index : call = .release 0 := by
    cases p : call.peer with
    | some i => rw [p] at chosen; cases chosen
    | none =>
      rw [p] at chosen
      exact (Option.some.inj chosen).symm
  rw [index] at atCall
  let o := observeWith contract submitted (matching w submitted)
  obtain ⟨reclaims,ready,delivered⟩ := outcomes w submitted
  have reclaim : o.reclaim = some submitted ↔ CanReturn w submitted := by
    rw [← ready]
    change o.reclaim = some submitted ↔ o.returned = .success
    rw [show o.reclaim = (if o.returned = .success then some submitted else none) from reclaims]
    by_cases ok : o.returned = .success <;> simp [ok]
  refine ⟨((admission_guard true row.phase).mp eligible).2,atCall,o,?_,reclaim,delivered,?_,?_⟩
  · rw [lookup_refines atRelease (issued_of_read atSend read)]
    rfl
  · intro no
    simp [no,Port.poll,here,Port.calls,guard]
  · intro next step moved
    cases ok : commit o with
    | false => simp [ok,Port.poll,here,Port.calls,guard] at step; exact (moved step.symm).elim
    | true =>
      have success : o.returned = .success := by
        simp [commit] at ok
        exact ok.1
      refine ⟨reclaim.mpr (ready.mp success),fun q live loan => ?_⟩
      simp [ok,Port.poll,here,Port.calls,guard] at step
      exact Port.release_requires_clear (c := {c with rest}) live loan step

#print axioms release
#print axioms preserves_copy
#print axioms preserves_original
#print axioms guard_exact
end Koto.Framed.Table
