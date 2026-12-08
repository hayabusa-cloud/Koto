import Proof.Preservation

namespace Koto.Sequence

/-- Sequencing that discards the first unrestricted result. -/
def Program.then : Program → Program → Program
  | .pure _, q => q
  | .seq a p, q => .seq a (p.then q)

theorem Program.then_assoc (p q r : Program) :
    (p.then q).then r = p.then (q.then r) := by
  induction p <;> simp_all [Program.then]

theorem Typed.then {p q : Program} {s : State} {mid out : Result}
    (first : Typed p s mid) (second : Typed q mid.state out) :
    Typed (p.then q) s out := by
  induction first with
  | pure => exact second
  | seq action _ ih => exact .seq action (ih second)

theorem Typed.final_wf {p : Program} {s : State} {out : Result}
    (typed : Typed p s out) (wf : s.WF) : out.state.WF := by
  induction typed with
  | pure => exact wf
  | seq action _ ih => exact ih (action.preserves_wf wf)

theorem checked_then {p q : Program} {s : State} {mid out : Result}
    (first : check p s = some mid) (second : check q mid.state = some out) :
    check (p.then q) s = some out := by
  obtain ⟨wf, first⟩ := check_iff.mp first
  exact check_iff.mpr ⟨wf, first.then (check_iff.mp second).2⟩

def State.frame (s : State) (extra : List Resource) : State :=
  { s with owned := s.owned ++ extra }

def Result.frame (out : Result) (extra : List Resource) : Result :=
  { out with state := out.state.frame extra }

theorem Action.Valid.frame {a : Action} {s next : State}
    (valid : a.Valid s next) (extra : List Resource) :
    a.Valid (s.frame extra) (next.frame extra) := by
  cases valid with
  | release owned =>
    simpa [State.frame, List.erase_append_left _ owned] using
      (Action.Valid.release (List.mem_append_left _ owned))
  | send => exact .send
  | recv => exact .recv
  | close => exact .close

theorem Typed.frame {p : Program} {s : State} {out : Result}
    (typed : Typed p s out) (extra : List Resource) :
    Typed p (s.frame extra) (out.frame extra) := by
  induction typed with
  | pure => exact .pure
  | seq action _ ih => exact .seq (action.frame extra) ih

theorem checked_frame {p : Program} {s : State} {out : Result}
    (accepted : check p s = some out) (extra : List Resource)
    (wf : (s.frame extra).WF) : check p (s.frame extra) = some (out.frame extra) :=
  check_iff.mpr ⟨wf, (check_iff.mp accepted).2.frame extra⟩

theorem Run.append {first middle last : Config} {xs ys : List Observation}
    (left : Run first xs middle) (right : Run middle ys last) :
    Run first (xs ++ ys) last := by
  induction left with
  | nil => exact right
  | cons step _ ih => exact .cons step (ih right)

end Koto.Sequence
