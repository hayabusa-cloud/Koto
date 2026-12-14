import Proof.PortRun

namespace Koto.Port

/-- The selected instruction is a static address in a fixed program. Only
    its position and input registers survive in the polling machine. -/
structure Direct where
  rest : List Op
  data : List Nat
  deriving DecidableEq, Repr

def erase (c : Cursor) : Direct := ⟨c.rest, c.data⟩

abbrev Reply := Bool × Option Nat

def attempts (events : List Event) : List Reply := events.filterMap fun
  | .poll _ ok v => some (ok,v)
  | _ => none

def invoke (m : Direct) (r : Reply) : Option Direct := do
  let op :: tail := m.rest | none
  guard (calls op = 1)
  if !r.1 then return m
  match op with
  | .recv _ n _ =>
    let some v := r.2 | none
    guard (v < n)
    return ⟨tail,m.data ++ [v]⟩
  | _ => return ⟨tail,m.data⟩

def execute : Direct → List Reply → Option Direct
  | d, [] => some d
  | d, r::rs => (invoke d r).bind fun x => execute x rs

private theorem drop_claim {l c r d} (h : relinquish l c r = some d) :
    erase d = erase c := by
  unfold relinquish at h
  simp only [bind,Option.bind_eq_some_iff] at h
  obtain ⟨_,_,_,_,h⟩ := h
  cases h
  rfl

private theorem passed (p : Prop) [Decidable p] : (∃ x, guard p = some x) ↔ p := by
  by_cases h : p <;> simp [guard,h]

theorem erase_poll {l c ok v d} (h : poll l c ok v = some d) :
    invoke (erase c) (ok,v) = some (erase d) := by
  cases ok with
  | false =>
    unfold poll at h
    cases hr : c.rest with
    | nil => simp [hr] at h
    | cons op tail =>
      simp [hr,bind,Option.bind_eq_some_iff,passed] at h
      simp [invoke,guard,erase,hr,h.1,← h.2.2]
  | true =>
    unfold poll at h
    cases hr : c.rest with
    | nil => simp [hr] at h
    | cons op tail =>
      cases op <;> cases v <;> simp [hr,calls,bind,Option.bind_eq_some_iff,passed] at h
      all_goals first
        | rw [drop_claim h]; simp [erase,invoke,hr,calls,guard]
        | subst d; simp [invoke,erase,hr,calls,guard]
        | obtain ⟨hv,rfl⟩ := h; simp_all [invoke,erase,calls,guard]

theorem erase_step {l c e d} (h : advance l c e = some d) :
    execute (erase c) (attempts [e]) = some (erase d) := by
  cases e with
  | poll w ok v =>
    simp [advance] at h
    simp [execute,attempts,erase_poll h.2]
  | move w owner =>
    simp [advance] at h
    rw [← h.2]
    rfl
  | host e =>
    cases e <;> simp [advance,bind,Option.bind_eq_some_iff] at h
    all_goals obtain ⟨_,_,_,_,h⟩ := h; rfl

theorem direct {l c d es} (h : run l c es = some d) :
    execute (erase c) (attempts es) = some (erase d) := by
  induction es generalizing c with
  | nil => cases h; rfl
  | cons e es ih =>
    simp only [run, Option.bind_eq_some_iff] at h
    obtain ⟨next,first,more⟩ := h
    have one := erase_step first
    have tail := ih more
    cases e <;> simp [attempts,execute] at one ⊢ <;> rw [one] <;> exact tail

def remaining (m : Direct) := (m.rest.map calls).sum

theorem invoke_cost {m n r} (h : invoke m r = some n) :
    remaining m = remaining n + (if r.1 then 1 else 0) := by
  obtain ⟨ok,v⟩ := r
  unfold invoke at h
  cases hr : m.rest with
  | nil => simp [hr] at h
  | cons op rest =>
    cases ok with
    | false =>
      simp [hr,bind,Option.bind_eq_some_iff] at h
      simp [← h.2]
    | true =>
      cases op <;> cases v <;> simp [hr,bind,Option.bind_eq_some_iff,calls,passed] at h
      all_goals first | subst n | obtain ⟨_,rfl⟩ := h
      all_goals simp [remaining,hr,calls,Nat.add_comm]

theorem consumption {m n rs budget residual} (h : execute m rs = some n)
    (metered : meter budget (rs.map Prod.fst) = some residual)
    (aligned : remaining m = budget.length) :
    remaining n = residual.length := by
  induction rs generalizing m budget with
  | nil => cases h; cases metered; exact aligned
  | cons r rs ih =>
    simp only [execute,Option.bind_eq_some_iff] at h
    simp only [List.map_cons,meter,Option.bind_eq_some_iff] at metered
    obtain ⟨d,step,more⟩ := h
    obtain ⟨next,pay,rest⟩ := metered
    apply ih more rest
    have := invoke_cost step
    cases budget with
    | nil => simp [spend] at pay
    | cons b bs =>
      cases e : r.1 <;> cases b <;> simp [spend,e] at pay this
      all_goals subst next; simp at aligned ⊢; omega

/-- A moved or suspended run has exactly one direct call per poll. Charging
    the same observations rules out resetting credit on a worker change. -/
theorem deadline {l c d es budget residual} (h : run l c es = some d)
    (paid : meter budget ((attempts es).map Prod.fst) = some residual)
    (size : remaining (erase c) = budget.length) :
    (attempts es).length + charge residual ≤ charge budget ∧
    (charge budget ≤ (attempts es).length → remaining (erase d) = 0) := by
  have count := consumption (direct h) paid size
  have debit := progress paid
  rw [List.length_map] at debit
  refine ⟨debit, fun enough => ?_⟩
  rw [count, finishes paid (by simpa using enough)]
  rfl

end Koto.Port
