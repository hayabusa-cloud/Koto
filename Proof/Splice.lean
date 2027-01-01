import Proof.Execution

/-! Execute two separately installed arrays, with arbitrary changes of boundary
and origin between events. Only the logical view concatenates or drops code. -/
namespace Koto.Splice

open Sequence (Action Value Flat)
open Execution (Event)

structure Image where
  left : Array Action
  right : Array Action
  value : Value

def Image.word (im : Image) := im.left.toList ++ im.right.toList

structure Frame where
  pc : Nat
  state : Sequence.State
  life : Lifetime.State

def view (im : Image) (s : Frame) : Execution.State :=
  ⟨⟨(⟨im.word.drop s.pc, im.value⟩ : Flat).raise, s.state⟩, s.life⟩

/-- One physical instruction address. An out-of-bounds lookup rejects. -/
abbrev Address := Sum Nat Nat

def address (im : Image) (i : Nat) : Address :=
  if i < im.left.size then .inl i else .inr (i - im.left.size)

def readAt (im : Image) : Address → Option Action
  | .inl i => im.left[i]?
  | .inr i => im.right[i]?

def fetch (im : Image) (i : Nat) := readAt im (address im i)

theorem fetch_eq (im : Image) (i : Nat) : fetch im i = im.word[i]? := by
  simp only [fetch, address, Image.word, List.getElem?_append, Array.length_toList,
    Array.getElem?_toList]
  split <;> rfl

/-- A read paired with its continuation. The index trace comes from executing
the request. A host event issues no instruction request. -/
inductive Request where
  | direct (out : Option Frame)
  | load (addr : Address) (use : Option Action → Option Frame)

def request (loans : Lifetime.Loans) (im : Image) (s : Frame) : Event → Request
  | .host e => .direct <|
      if Execution.HostAllowed loans s.state e then
        (Lifetime.advance loans s.life e).map (fun l => {s with life := l})
      else none
  | .poll supplied o => .load (address im s.pc) fun
    | none => none
    | some a =>
      if supplied = a then
        if o.control = .ok then do
          let next ← a.advance s.state
          let life ← Execution.retire loans a s.life
          some ⟨s.pc + 1, next, life⟩
        else some s
      else none

def issue (im : Image) : Request → List Address × Option Frame
  | .direct out => ([], out)
  | .load addr use => ([addr], use (readAt im addr))

def advance (loans : Lifetime.Loans) (im : Image) (s : Frame) (e : Event) :=
  (issue im (request loans im s e)).2

variable {loans : Lifetime.Loans} {im' : Image}

theorem advance_eq (loans : Lifetime.Loans) (im : Image) (s : Frame) (e : Event) :
    (advance loans im s e).map (view im) = Execution.advance loans (view im s) e := by
  cases e with
  | host e =>
    simp only [advance, request, issue, Execution.advance, view]
    by_cases ok : Execution.HostAllowed loans s.state e <;>
      simp only [ok, ↓reduceIte] <;> cases Lifetime.advance loans s.life e <;> rfl
  | poll supplied o =>
    have lookup : readAt im (address im s.pc) = im.word[s.pc]? := fetch_eq im s.pc
    simp only [advance, request, issue, Execution.advance, view, lookup]
    cases eq : im.word[s.pc]? with
    | none =>
      have bound := List.getElem?_eq_none_iff.mp eq
      rw [List.drop_eq_nil_of_le bound]
      rfl
    | some a =>
      rw [Sequence.instruction_tail eq]
      simp only [Flat.raise, List.foldr_cons]
      by_cases sent : supplied = a
      · subst supplied
        by_cases ok : o.control = .ok
        · simp only [ok, ↓reduceIte]
          cases a.advance s.state <;> cases Execution.retire loans a s.life <;> rfl
        · simp [ok, view, Flat.raise, Sequence.instruction_tail eq]
      · simp [sent]

theorem resume {im : Image} {s : Frame}
    (same : im'.word = im.word.drop s.pc) (value : im'.value = im.value) :
    view im' {s with pc := 0} = view im s := by
  simp [view, same, value]

/-- A change can also preserve a nonzero offset. A lease, an outstanding loan
and a partially serviced operation all stay with the current state. -/
inductive Run (loans : Lifetime.Loans) :
    Image → Frame → List Event → List Address → Image → Frame → Prop where
  | nil : Run loans im s [] [] im s
  | event (done : issue im (request loans im s e) = (reads, some mid))
      (rest : Run loans im mid es trace last t) :
      Run loans im s (e :: es) (reads ++ trace) last t
  | move {next : Image} {pc : Nat} {im : Image} {s : Frame}
      (same : next.word.drop pc = im.word.drop s.pc) (value : next.value = im.value)
      (rest : Run loans next {s with pc := pc} es trace last t) :
      Run loans im s es trace last t

variable {im : Image} {s t : Frame} {es : List Event} {trace : List Address}

theorem simulation (run : Run loans im s es trace im' t) :
    Execution.Run loans (view im s) es (view im' t) := by
  induction run with
  | nil => exact .nil
  | @event im s e reads mid _ _ _ _ done _ ih =>
    exact .cons (Execution.advance_iff.mp (by
      rw [← advance_eq, advance, done]
      rfl)) ih
  | @move _ _ _ _ next pc old f same value _ ih =>
    have eq : view next {f with pc := pc} = view old f := by simp [view, same, value]
    rw [eq] at ih
    exact ih

/-- An accepted source execution always has a physical realization. -/
theorem realize {last : Execution.State}
    (run : Execution.Run loans (view im s) es last) :
    ∃ reads t, Run loans im s es reads im t ∧ view im t = last := by
  induction es generalizing s with
  | nil => cases run; exact ⟨[], s, .nil, rfl⟩
  | cons e es ih =>
    cases run with
    | cons step rest =>
      have ok := Execution.advance_iff.mpr step
      rw [← advance_eq] at ok
      obtain ⟨mid, act, rfl⟩ := Option.map_eq_some_iff.mp ok
      obtain ⟨trace, t, r, v⟩ := ih rest
      let log := (issue im (request loans im s e)).1
      exact ⟨log ++ trace, t, .event (by rw [← act]; rfl) r, v⟩

/-- The direct interpreter fetches once per poll, including waits. -/
theorem reads (run : Run loans im s es trace im' t) :
    trace.length = (es.flatMap Event.observations).length := by
  induction run with
  | nil => rfl
  | move _ _ _ ih => exact ih
  | @event _ _ e _ _ _ _ _ _ done _ ih =>
    have log := congrArg Prod.fst done
    cases e <;> simp only [request, issue] at log <;>
      simp [← log, ih, Event.observations, Nat.add_comm]

def commits : Event → List Action
  | .host _ => []
  | .poll a o => if o.control = .ok then [a] else []

private theorem consume {first last : Execution.State}
    (run : Execution.Run loans first es last) :
    (Sequence.lower first.source.program).code =
      es.flatMap commits ++ (Sequence.lower last.source.program).code := by
  induction run with
  | nil => rfl
  | cons step _ ih =>
    cases step with
    | host => exact ih
    | wait pending => simpa [commits, pending] using ih
    | commit =>
      simp only [Sequence.lower] at ih ⊢
      simp [commits, ih]

/-- A conserved quantity across all replacements. Successful polls discharge
exactly one occurrence. No comparison of the two physical offsets is needed. -/
theorem balance (run : Run loans im s es trace im' t) :
    im.word.drop s.pc = es.flatMap commits ++ im'.word.drop t.pc := by
  simpa only [view, Sequence.lower_raise] using consume (simulation run)

theorem safety {state : Sequence.State} {out : Sequence.Result}
    (accepted : Sequence.check (view im ⟨0, state, {}⟩).source.program state = some out)
    (run : Run loans im ⟨0, state, {}⟩ es trace im' t) :
    t.state.WF ∧ Sequence.Typed (view im' t).source.program t.state out ∧
    Lifetime.Safe loans t.life ∧ Lifetime.WellFormed t.life ∧ Execution.Owned loans (view im' t) :=
  Execution.checked_execution_preserves accepted (simulation run)

end Koto.Splice
