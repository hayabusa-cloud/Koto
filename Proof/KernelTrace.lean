import Proof.KernelRunner

/-! Every execution prefix retains a source contract, a fresh resumption
    identity and a host state obtained by replay of exactly its I/O labels. -/
namespace Koto.Kernel
open Sequence (Resource)
open Installed (Host Slots replay)
variable {V W : Type} {I : Interface V} {P : Program V} {g : Gate V W}
  {slots : Slots} {loans : Lifetime.Loans} {ambient : W → Prop}
  {initial : List Resource} {Z : Port V}

inductive Run (P : Program V) (g : Gate V W) (loans : Lifetime.Loans) :
    Node V W → List (Label V W) → Node V W → Prop where
  | nil : Run P g loans m [] m
  | cons : Move P g loans m l n → Run P g loans n ls t → Run P g loans m (l :: ls) t

theorem Run.append (first : Run P g loans m a n) (rest : Run P g loans n b t) :
    Run P g loans m (a ++ b) t := by
  induction first with
  | nil => exact rest
  | cons step _ ih => exact .cons step (ih rest)

theorem Run.account (run : Run P g loans m ls n) :
    n.time.generation = m.time.generation + (ls.map Label.spent).sum ∧
    n.time.credit + (ls.map Label.spent).sum = m.time.credit ∧
    replay loans m.host (ls.flatMap Label.events) = some n.host := by
  induction run with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons step _ ih =>
    obtain ⟨generation,credit,observed⟩ := ih
    cases step <;> simp only [List.map_cons,List.sum_cons,Label.spent,List.flatMap_cons,
      Label.events,List.cons_append,List.nil_append] at *
    all_goals
      refine ⟨by omega,by omega,?_⟩
      first | exact observed | simp only [replay, *, Option.bind]

/-- A spent ticket cannot be used again, including after another save. -/
theorem Run.no_reuse (first : Move P g loans m (.resume token w v) n)
    (later : Run P g loans n ls t) :
    ¬ Move P g loans t (.resume token u y) last := by
  have gen := later.account.1
  intro repeatUse
  cases first
  cases repeatUse
  simp only at gen
  omega

/-- Host-only events and layout changes do not witness progress. A
    request can be saved, a saved request has an exact admission test,
    and an action admits exactly the replies allowed by the loan ledger. -/
def Frontier (P : Program V) (g : Gate V W) (loans : Lifetime.Loans) (Z : Port V)
    (m : Node V W) : Prop :=
  (∃ a v, m.focus = .active (.ret a) ∧ a.read = some v ∧ Z.result v ∧
    m.host.held = Z.finish.owned) ∨
  (∃ n, Move P g loans m .silent n) ∨ (∃ n, Move P g loans m .save n) ∨
  (∃ o a ks, m.focus = .parked o a ks ∧ ∀ token u v,
    (∃ n, Move P g loans m (.resume token u v) n) ↔
    token = m.time.generation ∧ 0 < m.time.credit ∧
    g.extendsTo m.time.world u = true ∧ g.permits u o a v = true) ∨
  (∃ a, ∀ b r, (∃ n, Move P g loans m (.io (.poll b r)) n) ↔
    b = a ∧ Installed.Permitted loans m.host.ledger a r)

theorem Safe.frontier (ok : Safe I ambient slots loans initial Z m) :
    Frontier P g loans Z m := by
  obtain ⟨_,s,physical,active⟩ := ok
  rcases m with ⟨f,t,h⟩
  cases f with
  | parked o a ks => exact .inr (.inr (.inr (.inl ⟨o,a,ks,rfl,fun _ _ _ => resume_iff⟩)))
  | active p =>
    change Typed I [] Z.effects s p Z.result Z.finish at active
    cases progress P active with
    | done read =>
      cases active with
      | ret val => exact .inl ⟨_,_,rfl,read,val.read read,physical.held⟩
    | step move => exact .inr (.inl ⟨_,.reduce move⟩)
    | request seen => exact .inr (.inr (.inl ⟨_,.save seen⟩))
    | action seen =>
      exact .inr (.inr (.inr (.inr ⟨_,fun _ _ => poll_iff physical active seen⟩)))

theorem Run.preserves_guarded (checked : Guarded word I P) (gate : g.Valid I ambient)
    (ok : Safe I ambient slots loans initial Z m) (run : Run P g loans m ls n) :
    Safe I ambient slots loans initial Z n := by
  induction run with
  | nil => exact ok
  | cons step _ ih => exact ih (step.preserves_guarded checked gate ok)

theorem Run.preserves (checked : Checked I P) (gate : g.Valid I ambient)
    (ok : Safe I ambient slots loans initial Z m) (run : Run P g loans m ls n) :
    Safe I ambient slots loans initial Z n :=
  run.preserves_guarded checked.guarded gate ok

theorem execution (checked : Checked I P) (gate : g.Valid I ambient)
    (world : ambient c.world) (wf : s.WF) (schema : Installed.fits slots s.owned)
    (typed : Typed I [] Z.effects s p Z.result Z.finish)
    (run : Run P g loans ⟨.active p,c,⟨s.owned,{}⟩⟩ ls n) :
    Safe I ambient slots loans s.owned Z n ∧ Frontier P g loans Z n ∧
    replay loans ⟨s.owned,{}⟩ (ls.flatMap Label.events) = some n.host ∧
    n.time.generation = c.generation + (ls.map Label.spent).sum ∧
    n.time.credit + (ls.map Label.spent).sum = c.credit := by
  have start : Safe I ambient slots loans s.owned Z ⟨.active p,c,⟨s.owned,{}⟩⟩ :=
    ⟨world,s,Physical.start wf schema,typed⟩
  have ok := run.preserves checked gate start
  exact ⟨ok,ok.frontier,run.account.2.2,run.account.1,run.account.2.1⟩

end Koto.Kernel
