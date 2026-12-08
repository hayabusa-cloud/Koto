import Proof.BranchExecution

/-! Value-dependent substitution at finite endpoint returns, including the
    physical loan ledger. A local handler may use the suspended tail once. -/

namespace Koto.HandlerCut

open Sequence (Value Action State Result)
open Branch (Program Typed)

/-- Open the selected body at the return site. -/
def bind (p : Program) (body : Value → Program) : Program :=
  match p with
  | .pure v => body v
  | .seq a rest => .seq a (bind rest body)
  | .receive yes no => .receive (bind yes body) (bind no body)

def Leaf (v : Value) : Program → Prop
  | .pure w => v = w
  | .seq _ rest => Leaf v rest
  | .receive yes no => Leaf v yes ∨ Leaf v no

theorem bind_assoc (p : Program) (k next : Value → Program) :
    bind (bind p k) next = bind p (fun v => bind (k v) next) := by
  induction p <;> simp_all [bind]

/-- The criterion tests exactly the continuations selected by a source leaf. -/
theorem typed_bind_iff {p : Program} {s : State} {mid out : Result}
    (prefixTyped : Typed p s mid) (k : Value → Program) :
    Typed (bind p k) s out ↔ ∀ v, Leaf v p → Typed (k v) mid.state out := by
  induction prefixTyped with
  | pure => simp [bind, Leaf]
  | seq valid _ ih =>
    constructor
    · intro combined
      cases combined with
      | seq actual tail =>
        cases valid.deterministic actual
        exact ih.mp tail
    · exact fun all => .seq valid (ih.mpr all)
  | receive valid _ _ left right =>
    constructor
    · intro combined
      cases combined with
      | receive actual yes no =>
        cases valid.deterministic actual
        intro v member
        exact member.elim (left.mp yes v) (right.mp no v)
    · intro all
      exact .receive valid (left.mpr (fun v h => all v (.inl h)))
        (right.mpr (fun v h => all v (.inr h)))

private theorem leaf_back {p q : Branch.Config} (step : Branch.Step p reply q) :
    Leaf v q.program → Leaf v p.program := by
  cases step with
  | commit | wait => exact id
  | @receive _ _ _ _ _ b _ => cases b <;> first | exact Or.inr | exact Or.inl

private theorem leaf_of_return {p q : Branch.Config} (run : Branch.Run p replies q) :
    Leaf v q.program → Leaf v p.program := by
  induction run with
  | nil => exact id
  | cons step _ ih => exact fun h => leaf_back step (ih h)

/-- Every leaf of a typed tree occurs under some legal successful abstract
    replies. A particular physical peer can further restrict the replies. -/
theorem leaf_iff_return (d : Typed p s mid) :
    Leaf v p ↔ ∃ replies, Branch.Run ⟨p,s⟩ replies ⟨.pure v,mid.state⟩ := by
  constructor
  · intro member
    induction d with
    | pure => cases member; exact ⟨[], .nil⟩
    | seq valid _ ih =>
      obtain ⟨replies, run⟩ := ih member
      exact ⟨⟨⟨0,.ok⟩,false⟩ :: replies, .cons (.commit valid) run⟩
    | receive valid _ _ left right =>
      rcases member with h | h
      · obtain ⟨replies, run⟩ := left h
        exact ⟨⟨⟨0,.ok⟩,true⟩ :: replies, .cons (.receive valid) run⟩
      · obtain ⟨replies, run⟩ := right h
        exact ⟨⟨⟨0,.ok⟩,false⟩ :: replies, .cons (.receive valid) run⟩
  · rintro ⟨_, run⟩
    exact leaf_of_return run rfl

open BranchExecution (Event)

private def extend (q : BranchExecution.State) (k : Value → Program) : BranchExecution.State :=
  { q with source := { q.source with program := bind q.source.program k } }

private theorem extend_step (step : BranchExecution.Step loans q e next) (k : Value → Program) :
    BranchExecution.Step loans (extend q k) e (extend next k) := by
  cases step with
  | host allowed change => exact .host allowed change
  | commit valid flow => exact .commit valid flow
  | @receive _ _ _ _ _ _ b valid => cases b <;> exact .receive valid
  | wait pending => exact .wait pending
  | waitReceive pending => exact .waitReceive pending

private theorem extend_run (run : BranchExecution.Run loans q events last) (k : Value → Program) :
    BranchExecution.Run loans (extend q k) events (extend last k) := by
  induction run with
  | nil => exact .nil
  | cons step _ ih => exact .cons (extend_step step k) ih

private theorem append_run (first : BranchExecution.Run loans q xs mid)
    (second : BranchExecution.Run loans mid ys last) :
    BranchExecution.Run loans q (xs ++ ys) last := by
  induction first with
  | nil => exact second
  | cons h _ ih => exact .cons h (ih second)

private theorem reflect_step {q : BranchExecution.State}
    (active : ∀ v, q.source.program ≠ .pure v)
    (step : BranchExecution.Step loans (extend q k) e after) :
    ∃ next, BranchExecution.Step loans q e next ∧ after = extend next k := by
  rcases q with ⟨⟨p,s⟩,life⟩
  cases p with
  | pure v => exact False.elim (active v rfl)
  | seq a rest =>
    cases step with
    | host allowed change => exact ⟨_, .host allowed change, rfl⟩
    | commit valid flow => exact ⟨_, .commit valid flow, rfl⟩
    | wait h => exact ⟨_, .wait h, rfl⟩
  | receive yes no =>
    cases step with
    | host allowed change => exact ⟨_, .host allowed change, rfl⟩
    | @receive _ _ _ _ _ _ b valid =>
      exact ⟨_, .receive valid, by cases b <;> rfl⟩
    | waitReceive h => exact ⟨_, .waitReceive h, rfl⟩

/-- At any finite observation, either the prefix is still active or execution
    has entered exactly the body selected by its return. -/
private theorem split_run {q : BranchExecution.State} (k : Value → Program) :
    BranchExecution.Run loans (extend q k) events last →
    (∃ pending, BranchExecution.Run loans q events pending ∧
      (∀ v, pending.source.program ≠ .pure v) ∧ last = extend pending k) ∨
    ∃ xs ys v mid midLife, events = xs ++ ys ∧
      BranchExecution.Run loans q xs ⟨⟨.pure v,mid⟩,midLife⟩ ∧
      BranchExecution.Run loans ⟨⟨k v,mid⟩,midLife⟩ ys last := by
  intro run
  induction events generalizing q with
  | nil =>
    cases run
    rcases q with ⟨⟨p,s⟩,life⟩
    cases p with
    | pure v => exact .inr ⟨[],[],v,s,life,rfl,.nil,.nil⟩
    | seq | receive => exact .inl ⟨_,.nil,(by intro v same; cases same),rfl⟩
  | cons e es ih =>
    rcases q with ⟨⟨p,s⟩,life⟩
    by_cases done : ∃ v, p = .pure v
    · obtain ⟨v,rfl⟩ := done
      exact .inr ⟨[],e::es,v,s,life,rfl,.nil,run⟩
    · cases run with
      | cons step tail =>
        obtain ⟨next,head,rfl⟩ := reflect_step (fun v same => done ⟨v,same⟩) step
        rcases ih tail with ⟨pending,pre,active,eq⟩ | ⟨xs,ys,v,mid,midLife,eq,left,right⟩
        · exact .inl ⟨pending,.cons head pre,active,eq⟩
        · exact .inr ⟨e::xs,ys,v,mid,midLife,congrArg (e :: ·) eq,.cons head left,right⟩

/-- A completed physical run splits at the return of the prefix. Both pieces
    share the actual session, owners and live loan ledger at that boundary. -/
theorem physical_cut {p : Program} {s : State} {loans : Lifetime.Loans} {k : Value → Program} :
    BranchExecution.Run loans ⟨⟨bind p k,s⟩,life⟩ events ⟨⟨.pure result,after⟩,lastLife⟩ ↔
    ∃ xs ys v mid midLife, events = xs ++ ys ∧
      BranchExecution.Run loans ⟨⟨p,s⟩,life⟩ xs ⟨⟨.pure v,mid⟩,midLife⟩ ∧
      BranchExecution.Run loans ⟨⟨k v,mid⟩,midLife⟩ ys ⟨⟨.pure result,after⟩,lastLife⟩ := by
  constructor
  · intro combined
    rcases split_run (q := ⟨⟨p,s⟩,life⟩) k combined with ⟨⟨⟨rest,_⟩,_⟩,_,active,eq⟩ | done
    · cases rest with
      | pure v => exact False.elim (active v rfl)
      | seq | receive => cases eq
    · exact done
  · rintro ⟨xs,ys,v,mid,midLife,rfl,left,right⟩
    exact append_run (extend_run left k) right

/-- After the prefix's polls the graph already represents the chosen body.
    Crossing the cut takes zero additional polls. -/
theorem graph_at_cut (image : Branch.Represents code pc (bind p k))
    (reached : BranchExecution.Run loans ⟨⟨p,s⟩,life⟩ xs ⟨⟨.pure v,mid⟩,midLife⟩) :
    ∃ dst, Branch.MachineRun code ⟨pc,s⟩ (xs.flatMap Event.replies) ⟨dst,mid⟩ ∧
      Branch.Represents code dst (k v) ∧
      Lifetime.Run loans life (xs.flatMap Event.lifetimes) midLife := by
  obtain ⟨dst,run,tail⟩ := (extend_run reached k).source_run.machine_run image
  exact ⟨dst,run,tail,reached.lifetime_run⟩

inductive Frontier
  | returned (v : Value)
  | offered (a : Action)
  deriving DecidableEq, Repr

def frontier : Program → Frontier
  | .pure v => .returned v
  | .seq a _ => .offered a
  | .receive _ _ => .offered (.recv .bool)

/-- The endpoint observer can see the next offer or return and the resource,
    session and loan states at every finite event prefix. -/
def Observes (loans : Lifetime.Loans) (q : BranchExecution.State) (events : List Event)
    (f : Frontier) (s : State) (life : Lifetime.State) : Prop :=
  ∃ p, BranchExecution.Run loans q events ⟨⟨p,s⟩,life⟩ ∧ frontier p = f

def Equivalent (loans : Lifetime.Loans) (s : State) (life : Lifetime.State) (p q : Program) : Prop :=
  ∀ events f after ledger,
    Observes loans ⟨⟨p,s⟩,life⟩ events f after ledger ↔
    Observes loans ⟨⟨q,s⟩,life⟩ events f after ledger

private theorem cancel_run (first : BranchExecution.Run loans start xs mid)
    (whole : BranchExecution.Run loans start (xs ++ ys) last) :
    BranchExecution.Run loans mid ys last := by
  induction first with
  | nil => exact whole
  | cons step _ ih =>
    cases whole with
    | cons other tail =>
      have same := (BranchExecution.advance_iff.mpr step).symm.trans (BranchExecution.advance_iff.mpr other)
      cases Option.some.inj same
      exact ih tail

theorem under_history (first : BranchExecution.Run loans start xs mid) :
    Observes loans start (xs ++ ys) f after ledger ↔ Observes loans mid ys f after ledger :=
  ⟨fun ⟨p,run,view⟩ => ⟨p,cancel_run first run,view⟩,
   fun ⟨p,run,view⟩ => ⟨p,append_run first run,view⟩⟩

private theorem change_body {start : BranchExecution.State} {k k' : Value → Program}
    (same : ∀ xs v mid midLife, BranchExecution.Run loans start xs ⟨⟨.pure v,mid⟩,midLife⟩ →
      Equivalent loans mid midLife (k v) (k' v))
    (seen : Observes loans (extend start k) events f after ledger) :
    Observes loans (extend start k') events f after ledger := by
  obtain ⟨p,run,view⟩ := seen
  rcases split_run k run with ⟨⟨⟨rest,s⟩,life⟩,pre,active,eq⟩ | ⟨xs,ys,v,mid,midLife,rfl,pre,post⟩
  · cases rest with
    | pure v => exact False.elim (active v rfl)
    | seq | receive =>
      cases eq
      exact ⟨_,extend_run pre k',view⟩
  · obtain ⟨rest,run',view'⟩ := (same xs v mid midLife pre ys f after ledger).mp ⟨_,post,view⟩
    exact ⟨rest,append_run (extend_run pre k') run',view'⟩

/-- Exact replacement criterion for a fixed prefix and physical host contract.
    Any distinguishable reachable tail yields a distinguishing whole history
    by prepending the history that reached it. -/
theorem replacement_iff {p : Program} {k k' : Value → Program} :
    Equivalent loans s life (bind p k) (bind p k') ↔
    ∀ xs v mid midLife, BranchExecution.Run loans ⟨⟨p,s⟩,life⟩ xs ⟨⟨.pure v,mid⟩,midLife⟩ →
      Equivalent loans mid midLife (k v) (k' v) := by
  constructor
  · intro whole xs v mid midLife reached ys f after ledger
    exact (under_history (extend_run reached k)).symm.trans
      ((whole (xs ++ ys) f after ledger).trans (under_history (extend_run reached k')))
  · intro tails events f after ledger
    exact ⟨change_body (start := ⟨⟨p,s⟩,life⟩) tails,
      change_body (start := ⟨⟨p,s⟩,life⟩)
        (fun xs v mid ml h es obs st l => (tails xs v mid ml h es obs st l).symm)⟩

def SessionFree : Program → Prop
  | .pure _ => True
  | .seq (.release _) rest => SessionFree rest
  | .seq _ _ | .receive _ _ => False

private def remaining : Sequence.Session → Nat
  | .end => 1
  | .send _ tail | .recv _ tail => remaining tail + 1

private def rank (s : State) := s.session.elim 0 remaining

private theorem decreasing (d : Typed p s out) : rank out.state ≤ rank s := by
  induction d with
  | pure => exact Nat.le_refl _
  | seq a _ tail =>
    apply Nat.le_trans tail
    cases a <;> simp [rank, remaining]
  | receive a _ _ left _ =>
    apply Nat.le_trans left
    cases a <;> simp [rank, remaining]

/-- In the finite single-endpoint grammar every session action consumes a
    constructor. Equal endpoint states therefore characterize an identity
    session path even when the computation releases owned resources. -/
theorem session_free_iff (d : Typed p s out) : SessionFree p ↔ s.session = out.state.session := by
  induction d with
  | pure => simp [SessionFree]
  | seq a tail ih =>
    cases a with
    | release => exact ih
    | send | recv | close =>
      change False ↔ _
      constructor
      · exact False.elim
      · intro eq
        have bound := decreasing tail
        simp only [rank, ← eq, Option.elim, remaining] at bound
        omega
  | receive a left _ _ _ =>
    cases a
    change False ↔ _
    constructor
    · exact False.elim
    · intro eq
      have bound := decreasing left
      simp only [rank, ← eq, Option.elim, remaining] at bound
      omega

/-- Capture at one neutral Boolean-result operation. The generic handler
    boundary has empty owned rows. Both answers must preserve its promised
    result type and output session. -/
structure Capture where
  input : Option Sequence.Session
  resultType : Sequence.Ty
  endSession : Option Sequence.Session
  body : Bool → Program
  checked : ∀ b, Typed (body b) ⟨[],input⟩ ⟨resultType,⟨[],endSession⟩⟩

def Capture.output (saved : Capture) : Result := ⟨saved.resultType,⟨[],saved.endSession⟩⟩

theorem Capture.identity_iff (saved : Capture) :
    saved.input = saved.endSession ↔ ∀ b, SessionFree (saved.body b) :=
  ⟨fun h b => (session_free_iff (saved.checked b)).mpr h,
   fun free => (session_free_iff (saved.checked false)).mp (free false)⟩

inductive Decision
  | stop (rest : Program)
  | resume (answer : Bool) (after : Value → Program)

/-- At a resume, the selected continuation may itself return into more code. -/
def Decision.open (saved : Capture) : Decision → Program
  | .stop p => p
  | .resume b after => bind (saved.body b) after

inductive Admitted (saved : Capture) (s : State) (out : Result) : Decision → Prop where
  | stop : saved.input = saved.endSession → Typed rest s out → Admitted saved s out (.stop rest)
  | resume : s = ⟨[],saved.input⟩ →
      (∀ v, Leaf v (saved.body b) → Typed (after v) saved.output.state out) →
      Admitted saved s out (.resume b after)

def Disposition (saved : Capture) (s : State) : Decision → Prop
  | .stop _ => saved.input = saved.endSession
  | .resume _ _ => s = ⟨[],saved.input⟩

private theorem admit_open (saved : Capture) (s : State) (out : Result) (d : Decision) :
    Admitted saved s out d ↔ Typed (d.open saved) s out ∧ Disposition saved s d := by
  cases d with
  | stop =>
    exact ⟨fun h => by cases h with | stop same tail => exact ⟨tail,same⟩,
      fun ⟨tail,same⟩ => .stop same tail⟩
  | resume b after =>
    constructor
    · intro h
      cases h with
      | resume eq bodies => exact ⟨eq ▸ (typed_bind_iff (saved.checked b) after).mpr bodies,eq⟩
    · rintro ⟨tail,eq⟩
      change s = _ at eq
      subst s
      exact .resume rfl ((typed_bind_iff (saved.checked b) after).mp tail)

/-- Source admission is exactly target typing together with a legal use of
    the saved capability at each reachable decision. The use proof erases. -/
theorem handler_admission (typed : Typed clause s mid) (saved : Capture)
    (choose : Value → Decision) :
    (∀ v, Leaf v clause → Admitted saved mid.state out (choose v)) ↔
    Typed (bind clause (fun v => (choose v).open saved)) s out ∧
      (∀ v, (∃ rs, Branch.Run ⟨clause,s⟩ rs ⟨.pure v,mid.state⟩) →
        Disposition saved mid.state (choose v)) := by
  rw [typed_bind_iff typed]
  constructor
  · intro all
    exact ⟨fun v h => ((admit_open ..).mp (all v h)).1,
      fun v h => ((admit_open ..).mp (all v ((leaf_iff_return typed).mpr h))).2⟩
  · rintro ⟨typedBodies,legal⟩ v h
    exact (admit_open ..).mpr ⟨typedBodies v h,legal v ((leaf_iff_return typed).mp h)⟩

def closing : Capture :=
  { input := some .end
    resultType := .bool
    endSession := none
    body := fun b => .seq .close (.pure (.bool b))
    checked := fun _ => .seq .close .pure }

/-- Erased endpoint code cannot decide source admission. Discarding a saved
    close and issuing the very same close has the same code as resuming it. -/
theorem closing_provenance (b : Bool) :
    let resumed := Decision.resume b Program.pure
    let discarded := Decision.stop (closing.body b)
    resumed.open closing = discarded.open closing ∧
      Admitted closing ⟨[],some .end⟩ closing.output resumed ∧
      ¬Admitted closing ⟨[],some .end⟩ closing.output discarded ∧
      (∀ p, Typed p ⟨[],some .end⟩ closing.output → ¬SessionFree p) := by
  dsimp only
  refine ⟨rfl, (admit_open ..).mpr ⟨closing.checked b, rfl⟩, ?_, ?_⟩
  · intro h
    cases h with | stop same _ => cases same
  · intro p d free
    exact Option.some_ne_none _ ((session_free_iff d).mp free)

end Koto.HandlerCut
