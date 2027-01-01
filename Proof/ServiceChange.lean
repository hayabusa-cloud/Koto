import Proof.RoleContract

/-! A contract constrains the choice at the last input commit. After that
    point even a different implementation must finish the chosen reply.
    The proof labels are absent from the executable endpoint. -/
namespace Koto.Role.ServiceChange
open Branch (Code)
open Contract (Transition)
open EndpointTarget (Row actionTag)

/-- An unfinished request still owns its input prefix. A decided request
    needs only the outstanding reply and its successor. -/
inductive Cursor where
  | reading (state received : Bits)
  | writing (pending successor : Bits)
  deriving DecidableEq, Repr

def Cursor.valid (c : Contract) : Cursor → Bool
  | .reading s xs => s.length == c.stateWidth && xs.length < c.inputWidth
  | .writing ys t => t.length == c.stateWidth && !ys.isEmpty && ys.length ≤ c.replyWidth

def Cursor.offer : Cursor → Nat
  | .reading .. => actionTag (.recv .bool)
  | .writing ys _ => actionTag (.send (.bool (ys.headD false)))

def drain (ys t : Bits) : Cursor :=
  if ys.tail.isEmpty then .reading t [] else .writing ys.tail t

def Cursor.commit (c : Contract) (f : Transition) (bit : Bool) : Cursor → Cursor
  | .reading s xs =>
    let input := xs ++ [bit]
    if input.length < c.inputWidth then .reading s input else
      let result := f s input
      .writing result.1 result.2
  | .writing ys t => drain ys t

structure Event where
  offer : Nat
  observed : Sequence.Observation
  bit : Bool

def Event.poll (e : Event) : Poll := ⟨e.observed.control == .ok, e.bit⟩

/-- The specification mentions neither an implementation nor an address.
    A host's reported progress is independent of logical commitment. -/
def Permitted (c : Contract) (x : Cursor) (e : Event) (y : Cursor) : Prop :=
  e.offer = x.offer ∧
  if e.observed.control ≠ .ok then y = x else
    match x with
    | .reading s xs =>
      let input := xs ++ [e.bit]
      if input.length < c.inputWidth then y = .reading s input else
        input.length = c.inputWidth ∧
        ∃ reply next, y = .writing reply next ∧ reply.length = c.replyWidth ∧
          next.length = c.stateWidth ∧
          ∀ law ∈ c.laws, law.eval (s ++ input ++ reply ++ next) = true
    | .writing ys t => y = drain ys t

structure Image where
  code : Code
  labels : List Cursor

def rowOK (c : Contract) (f : Transition) (m : Image) (i : Nat) : Bool :=
  match m.labels[i]?, m.code[i]? with
  | some x, some inst =>
    let r := EndpointTarget.row i inst
    x.valid c && r.offer == x.offer &&
      m.labels[r.yes]? == some (x.commit c f true) &&
      m.labels[r.no]? == some (x.commit c f false)
  | _, _ => false

def check (c : Contract) (initial : Bits) (f : Transition) (m : Image) : Bool :=
  m.labels.length == m.code.length && m.labels[0]? == some (.reading initial []) &&
    (List.range m.labels.length).all (rowOK c f m)

def Certified (c : Contract) (initial : Bits) (m : Image) : Prop :=
  ∃ f, c.Conforms f ∧ check c initial f m = true

variable {c : Contract} {initial : Bits} {a b : Image} {i j : Nat} {x : Cursor}

theorem start (ok : Certified c initial a) :
    a.labels[0]? = some (.reading initial []) := by
  obtain ⟨_,_,h⟩ := ok
  simp only [check, Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.2

/-- Every poll has an offer and a position. A retry uses the same address.
    The proof tests the actual rows read by the portable target. -/
theorem progress (ok : Certified c initial a) (atPC : a.labels[i]? = some x)
    (q : Poll) :
    ∃ j, target a.code q i = some (x.offer, j) ∧ (q.commit = false → j = i) ∧
      ∃ y, a.labels[j]? = some y ∧
        ∀ e : Event, e.poll = q → e.offer = x.offer → Permitted c x e y := by
  obtain ⟨f, laws, checked⟩ := ok
  simp only [check, Bool.and_eq_true] at checked
  have h := List.all_eq_true.mp checked.2 i (List.mem_range.mpr (List.getElem?_eq_some_iff.mp atPC).choose)
  unfold rowOK at h
  rw [atPC] at h
  cases line : a.code[i]? with
  | none => simp [line] at h
  | some inst =>
    rw [line] at h
    let r := EndpointTarget.row i inst
    have cells : x.valid c = true ∧ r.offer = x.offer ∧
        a.labels[r.yes]? = some (x.commit c f true) ∧
        a.labels[r.no]? = some (x.commit c f false) := by
      simpa [r, and_assoc] using h
    obtain ⟨valid,offer,yes,no⟩ := cells
    refine ⟨r.next i q.commit q.bit, ?_, ?_,
      if q.commit then x.commit c f q.bit else x, ?_, ?_⟩
    · simp [target, EndpointTarget.fetch_some line, r, show (EndpointTarget.row i inst).offer = x.offer from offer]
    · intro wait
      simp [Row.next, wait]
    · cases q with
      | mk commit bit => cases commit <;> cases bit <;> simp [Row.next, atPC, yes, no]
    · intro e polled offered
      subst q
      refine ⟨offered, ?_⟩
      by_cases done : e.observed.control = .ok
      · simp only [Event.poll, done, beq_self_eq_true, ↓reduceIte, ne_eq, not_true_eq_false]
        cases x with
        | writing => rfl
        | reading s xs =>
          simp only [Cursor.valid, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at valid
          simp only [Cursor.commit]
          split
          · rfl
          · have size : (xs ++ [e.bit]).length = c.inputWidth := by
              simp only [List.length_append, List.length_cons, List.length_nil] at *
              omega
            exact ⟨size, _, _, rfl, laws s _ valid.1 size⟩
      · simp [Event.poll, done]

/-- A single optional address per old instruction. No history tag or
    run-time inspection of the state, input or reply is required. -/
def table (a b : Image) : List (Option Nat) :=
  a.labels.map fun x => b.labels.findIdx? (· == x)

theorem preserved (atPC : a.labels[i]? = some x)
    (hit : (table a b)[i]? = some (some j)) : b.labels[j]? = some x := by
  simp only [table, List.getElem?_map, atPC, Option.map_some, Option.some.injEq] at hit
  obtain ⟨lt, eq, _⟩ := List.findIdx?_eq_some_iff_getElem.mp hit
  exact List.getElem?_eq_some_iff.mpr ⟨lt, eq_of_beq eq⟩

theorem domain (atPC : a.labels[i]? = some x) :
    ((table a b)[i]?.join).isSome = true ↔ ∃ j : Nat, b.labels[j]? = some x := by
  simp [table, atPC, List.findIdx?_isSome, List.any_eq_true, List.mem_iff_getElem?]

variable {H : Type} (host : H → Event → H → Prop)

/-- An arbitrary host relation can retain loans, progress, failures and
    observations of other participants. Switching leaves that host intact. -/
inductive Execution (c : Contract) (initial : Bits) :
    Image → Nat → H → List Event → Image → Nat → H → Prop where
  | stop : Execution c initial m pc h [] m pc h
  | poll : target m.code e.poll pc = some (e.offer, dst) → host h e k →
      Execution c initial m dst k es n endPC final →
      Execution c initial m pc h (e :: es) n endPC final
  | replace : Certified c initial m' → (table m m')[pc]? = some (some dst) →
      Execution c initial m' dst h es n endPC final →
      Execution c initial m pc h es n endPC final

inductive History (c : Contract) : Cursor → H → List Event → Cursor → H → Prop where
  | stop : History c cur h [] cur h
  | poll : Permitted c cur e y → host h e k → History c y k es z final →
      History c cur h (e :: es) z final

variable {host} {h k : H} {es : List Event}

/-- Reconstruct the same observations and final host for any finite
    execution, including a cut after only part of a message. -/
theorem soundness (run : Execution host c initial a i h es b j k)
    (ok : Certified c initial a) (atPC : a.labels[i]? = some x) :
    Certified c initial b ∧ ∃ y, b.labels[j]? = some y ∧ History host c x h es y k := by
  induction run generalizing x with
  | stop => exact ⟨ok, x, atPC, .stop⟩
  | replace installed hit _ ih => exact ih installed (preserved atPC hit)
  | @poll _ _ _ e _ _ _ _ _ _ fetched event _ ih =>
    obtain ⟨_,step,_,y,atNext,allows⟩ := progress ok atPC e.poll
    rw [fetched] at step
    obtain ⟨offer,rfl⟩ := Prod.mk.inj (Option.some.inj step)
    obtain ⟨endOK,z,last,tail⟩ := ih ok atNext
    exact ⟨endOK,z,last,.poll (allows e rfl offer) event tail⟩

end Koto.Role.ServiceChange
