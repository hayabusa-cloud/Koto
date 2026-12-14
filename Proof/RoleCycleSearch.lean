import Proof.RoleCycle

/-! Search a finite source prefix for a strict recurrence. A miss carries
    no conclusion about termination. Only an accepted witness is emitted. -/
namespace Koto.RecursiveFunctions.Usage.Roles.Cycle

/-- Follow only the next argument or function selected by call-by-value. -/
def focused (x : Term) : Term → Bool
  | .app f a => decide (x = .app f a) || (if isValue f then focused x a else focused x f)
  | .inst f => decide (x = .inst f) || focused x f
  | y => decide (x = y)

private theorem focused_self (x : Term) : focused x x = true := by
  cases x <;> simp [focused]

theorem focused_sound (h : focused x y = true) : ∃ fs, y = plug fs x := by
  induction y with
  | app f a hf ha =>
    simp only [focused,Bool.or_eq_true,decide_eq_true_eq] at h
    rcases h with rfl | hit
    · exact ⟨[],rfl⟩
    split at hit
    next v =>
      obtain ⟨fs,rfl⟩ := ha hit
      exact ⟨.argument f ((value_iff _).mp v)::fs,rfl⟩
    next =>
      obtain ⟨fs,rfl⟩ := hf hit
      exact ⟨.function a::fs,rfl⟩
  | inst f ih =>
    simp only [focused,Bool.or_eq_true,decide_eq_true_eq] at h
    rcases h with rfl | hit
    · exact ⟨[],rfl⟩
    obtain ⟨fs,rfl⟩ := ih hit
    exact ⟨.typeArgument::fs,rfl⟩
  | _ => simp [focused] at h; exact ⟨[],h.symm⟩

theorem focused_complete (notDone : ¬ Value x) (fs : Stack) : focused x (plug fs x) = true := by
  induction fs with
  | nil => exact focused_self x
  | cons f fs ih =>
    cases f with
    | typeArgument => simp [plug,Frame.plug,focused,ih]
    | argument g v => simp [plug,Frame.plug,focused,(value_iff _).mpr v,ih]
    | function a =>
      have notReady : isValue (plug fs x) = false := by
        cases fs with
        | nil => exact Bool.eq_false_iff.mpr (fun v => notDone ((value_iff _).mp v))
        | cons g gs => cases g <;> rfl
      simp [plug,Frame.plug,focused,notReady,ih]

private def test (n : Nat) (e : Term) (i j : Nat) : Option (Cycle (Fin n)) :=
  let first := observe n i e
  let lap := observe n j first.remaining
  if 0 < lap.work + lap.word.length ∧ focused first.remaining lap.remaining then
    some ⟨first.word,lap.word,first.work,lap.work⟩
  else none

/-- Search shortest stems first and shortest laps within each stem. -/
def search (n : Nat) (e : Term) (fuel : Nat) : Option (Cycle (Fin n)) :=
  (List.range fuel).findSome? fun i =>
    (List.range (fuel-i)).findSome? fun j => test n e i (j+1)

theorem search_sound (ok : search n e fuel = some c) : c.Certifies e := by
  obtain ⟨_,i,_,_,hit,_⟩ := List.findSome?_eq_some_iff.mp ok
  obtain ⟨_,j,_,_,lap,_⟩ := List.findSome?_eq_some_iff.mp hit
  simp only [test] at lap
  split at lap
  next yes =>
    obtain rfl := Option.some.inj lap
    obtain ⟨fs,eq⟩ := focused_sound yes.2
    exact ⟨yes.1,_,fs,(observe n i e).path,eq ▸ (observe n (j+1) (observe n i e).remaining).path⟩
  next => contradiction

/-- No whole-program recurrence is required. If any positive lap returns to
    the same strict focus, a sufficiently long search finds a certificate. -/
theorem search_complete {c : Cycle (Fin n)} (cert : c.Certifies e) :
    ∃ bound, ∀ fuel ≥ bound, (search n e fuel).isSome = true := by
  obtain ⟨pos,x,fs,p,q⟩ := cert
  have nv : ¬ Value x := by
    intro v
    obtain ⟨cost,word,_⟩ := q.of_value v
    rw [cost,word] at pos
    contradiction
  obtain ⟨i,_,_,first⟩ := p.found
  subst x
  obtain ⟨j,cost,word,last⟩ := q.found
  cases j with
  | zero =>
    change 0 = _ at cost
    change [] = _ at word
    rw [← cost,← word] at pos
    contradiction
  | succ j =>
    refine ⟨i+j+1,fun fuel le => ?_⟩
    cases h : search n e fuel with
    | some => rfl
    | none =>
      have miss := List.findSome?_eq_none_iff.mp
        (List.findSome?_eq_none_iff.mp h i (List.mem_range.mpr (by omega))) j
        (List.mem_range.mpr (by omega))
      simp [test,cost,word,last,pos,focused_complete nv] at miss

end Koto.RecursiveFunctions.Usage.Roles.Cycle
