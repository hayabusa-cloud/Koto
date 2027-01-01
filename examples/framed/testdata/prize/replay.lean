-- Both owner histories and every cut come from this one run.
theorem recorded : Corresponds play := joint (by decide +kernel)
theorem handoff : Witness play := simultaneous recorded (by decide +kernel)

def forced := play.map fun m => match m with
  | .change false dst => Mark.change true dst
  | m => m

def swapped := play.map fun m => match m with
  | .poll e seat dst xs => Mark.poll e (1-seat) dst xs
  | .drive seat xs => .drive (1-seat) xs
  | m => m

def unpaid := play.modify (play.length - 1) fun m => match m with
  | .drive seat xs => .drive seat xs.dropLast
  | m => m

theorem rejected :
    accepts forced = false ∧ accepts swapped = false ∧ accepts unpaid = false := by decide +kernel

-- Move both first-round loans ahead of the decision. The two complete
-- owner histories and the service replay alone cannot detect this edit.
def premature : List Mark :=
  let driving := fun m => match m with | Mark.drive .. => true | _ => false
  let (calls,rest) := play.span (!driving ·)
  let (drives,tail) := rest.span driving
  let initial := calls ++ drives
  let empty := calls.map fun m => match m with
    | .poll e seat dst _ => Mark.poll e seat dst []
    | m => m
  [.drive 0 (trace initial 0), .drive 1 (trace initial 1)] ++ empty ++ tail

theorem reordered :
    polls premature = polls play ∧
    trace premature 0 = trace play 0 ∧ trace premature 1 = trace play 1 ∧
    replay false 0 0 premature = true ∧ accepts premature = false ∧ ¬Corresponds premature := by
  refine ⟨rfl, rfl, rfl, by decide +kernel, by decide +kernel, ?_⟩
  intro valid
  have mismatch : queued (trace (premature.take 1) 0) ≠ replies 0 0 (polls (premature.take 1)) :=
    by decide +kernel
  exact mismatch (valid.agreement 1 0)

#print axioms recorded
#print axioms handoff
#print axioms rejected
#print axioms reordered
end Prize
