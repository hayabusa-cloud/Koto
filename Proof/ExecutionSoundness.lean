import Proof.Installed
import Proof.SavedStack

/-! Link saved source contexts to independently running endpoint and host
    machines. The installed endpoint is open to arbitrary host schedules.
    Each prefix has a typed residual and an exact criterion for its next poll. -/
namespace Koto.Installed

open Sequence (Resource Action)
open BranchExecution (Event)
open EndpointTarget (table actionTag valueTag)

variable {slots : Slots} {code : Branch.Code} {pc dst : Nat} {loans : Lifetime.Loans}
  {s t : BranchExecution.State} {e : Event} {events : List Event} {out : Sequence.Result}

/-- Every original handle is either still held or has been retired once. -/
def Partition (initial : List Resource) (h : Host) : Prop :=
  (∀ r, r ∈ initial ↔ r ∈ h.held ∨ r ∈ h.ledger.retired) ∧
  (∀ r ∈ h.held, r ∉ h.ledger.retired)

theorem Partition.start (rs : List Resource) : Partition rs ⟨rs,{}⟩ := by
  simp [Partition]

theorem Partition.after (p : Partition initial (view s))
    (wf : s.source.state.WF) (step : BranchExecution.Step loans s e t) :
    Partition initial (view t) := by
  cases step with
  | host allowed step =>
    cases step with
    | release => exact False.elim allowed
    | _ => exact p
  | commit valid flow =>
    cases valid with
    | @release rs r sess has =>
      cases flow
      constructor
      · intro x
        rw [p.1]
        by_cases same : x = r
        · subst x
          simp [view,has]
        · simp [view,same,List.mem_erase_of_ne]
      · intro x mem
        have ne : x ≠ r := by
          rintro rfl
          exact List.Nodup.not_mem_erase wf mem
        exact fun h => (List.mem_cons.mp h).elim ne (p.2 x (List.mem_of_mem_erase mem))
    | _ => subst_vars; exact p
  | receive valid => cases valid; exact p
  | _ => exact p

theorem partition_run (h : Ready slots code pc s out) (p : Partition initial (view s))
    (run : BranchExecution.Run loans s events t) : Partition initial (view t) := by
  induction run generalizing pc with
  | nil => exact p
  | cons step _ ih =>
    obtain ⟨wf,typed⟩ := Branch.check_iff.mp h.1
    obtain ⟨_,_,rep⟩ := project_step step typed h.2.1 h.2.2
    exact ih (h.after step rep) (p.after wf step)

/-- A host can report any noncommitting outcome. An attempted retirement
    must wait for *all* live borrowers of the same handle. -/
def Permitted (loans : Lifetime.Loans) (l : Lifetime.State)
    (a : Action) (r : Branch.Reply) : Prop :=
  r.observation.control = .ok → ∀ x, a = .release x → Lifetime.Clear loans l x

theorem permission {a : Action} {r : Branch.Reply} {u : Sequence.State}
    (p : Partition initial (view s)) (valid : a.Valid s.source.state u) :
    (observe loans (view s) (.poll a r)).isSome ↔ Permitted loans s.lifetime a r := by
  rcases s with ⟨⟨prog,st⟩,l⟩
  change a.Valid st u at valid
  by_cases ok : r.observation.control = .ok
  · cases valid with
    | @release rs x sess has =>
      have fresh : x ∉ l.retired := p.2 _ has
      simp [observe,ok,view,Execution.retire,Lifetime.advance,fresh,Permitted]
    | _ => simp [observe,ok,Execution.retire,Permitted]
  · simp [observe,ok,Permitted]

/-- Observable progress is a return satisfying the contract or one
    definite action. For that action, the criterion is exact for every
    progress count, control result and value. -/
def Progress (loans : Lifetime.Loans) (slots : Slots) (rows : List EndpointTarget.Row)
    (pc : Nat) (h : Host) (out : Sequence.Result) : Prop :=
  ∃ row, rows[pc]? = some row ∧
    ((∃ v, row.offer = valueTag v ∧ v.type = out.type ∧ h.held = out.state.owned) ∨
     (∃ a, decode slots row.offer = some a ∧ ∀ b reply,
       ((next rows slots pc (.poll b reply)).isSome ∧
        (observe loans h (.poll b reply)).isSome) ↔
         b = a ∧ Permitted loans h.ledger a reply))

private theorem offer_progress {a : Action} {u : Sequence.State}
    (p : Partition initial (view s)) (schema : fits slots (view s).held)
    (valid : a.Valid s.source.state u)
    (fetch : (table code)[pc]? = some ⟨actionTag a,yes,no⟩) :
    Progress loans slots (table code) pc (view s) out := by
  have name := named_valid schema valid
  refine ⟨_,fetch,.inr ⟨a,decode_action name,?_⟩⟩
  intro b r
  rw [offered_iff fetch name rfl]
  exact and_congr_right fun eq => eq.symm ▸ permission p valid

theorem progress (h : Ready slots code pc s out) (p : Partition initial (view s)) :
    Progress loans slots (table code) pc (view s) out := by
  rcases s with ⟨⟨prog,st⟩,l⟩
  obtain ⟨_,typed⟩ := Branch.check_iff.mp h.1
  have rep : Branch.Represents code pc prog := h.2.2
  change Branch.Typed prog st out at typed
  cases rep with
  | pure fetch =>
    cases typed
    exact ⟨_,EndpointTarget.ret_offer fetch,.inl ⟨_,rfl,rfl,rfl⟩⟩
  | seq fetch =>
    cases typed with
    | seq valid _ => exact offer_progress p h.2.1 valid (EndpointTarget.action_offer fetch)
  | receive fetch =>
    cases typed with
    | receive valid _ _ => exact offer_progress p h.2.1 valid (EndpointTarget.receive_offer fetch)

/-- The preorder layout uses absolute addresses. The simulation also
    accepts other layouts (including shared tails) via matchCode. -/
def layout : Branch.Program → Nat → Branch.Code
  | .pure v, _ => [.ret v]
  | .seq a p, i => .action a (i+1) :: layout p (i+1)
  | .receive y n, i =>
    let yes := layout y (i+1)
    let no := i+1+yes.length
    .receive (i+1) no :: (yes ++ layout n no)

theorem layout_at (p : Branch.Program) (before after : Branch.Code) :
    Branch.Represents (before ++ (layout p before.length ++ after)) before.length p := by
  induction p generalizing before after with
  | pure v => exact .pure (by simp [layout])
  | seq a p ih =>
    apply Branch.Represents.seq (next := before.length+1)
    · simp [layout]
    · have sub := ih (before ++ [.action a (before.length+1)]) after
      rw [List.append_assoc,List.length_append] at sub
      exact sub
  | receive y n iy ino =>
    let yes := layout y (before.length+1)
    let no := before.length+1+yes.length
    let test := Branch.Instruction.receive (before.length+1) no
    apply Branch.Represents.receive (yes := before.length+1) (no := no)
    · simp [layout,no,yes]
    · simpa [layout,test,no,yes] using iy (before ++ [test]) (layout n no ++ after)
    · simpa [layout,test,no,yes,Nat.add_assoc,Nat.add_comm 1] using ino (before ++ test :: yes) after

theorem layout_checked (p : Branch.Program) :
    Branch.matchCode (layout p 0) 0 p = true :=
  Branch.matchCode_complete (by simpa using layout_at p [] [])

open SavedStack (Stack OpenFrame Frame plug)
variable {Op : Type} {Answer : Op → Type} {E X : Type}

/-- The residual effect row has no unanswered operations. A question with
    an empty answer type is still an operation. -/
def Closed : EffectHandler.Tree Op Answer X → Prop
  | .ret _ => True
  | .act _ t => Closed t
  | .recv k => ∀ b, Closed (k b)
  | .ask .. => False

theorem closed_iff (t : EffectHandler.Tree Op Answer Sequence.Value) :
    Closed t ↔ ∃ b, EffectHandler.endpoint t = some b := by
  induction t with
  | ret v => exact ⟨fun _ => ⟨_,rfl⟩,fun _ => trivial⟩
  | act a t ih =>
    cases h : EffectHandler.endpoint t <;> simp [Closed,ih,EffectHandler.endpoint,h]
  | recv k ih =>
    cases hy : EffectHandler.endpoint (k true) <;> cases hn : EffectHandler.endpoint (k false) <;>
      simp [Closed,ih,EffectHandler.endpoint,Bool.forall_bool,hy,hn]
  | ask => simp [Closed,EffectHandler.endpoint]

/-- Source conditions on open frames, with no graph or machine premise. -/
def Admissible (p : OpenHandler.Frames Op Answer E Sequence.Value) (env : E)
    (initial : Sequence.State) (out : Sequence.Result) : Prop :=
  initial.WF ∧ OpenHandler.obligations p env ∧ Closed (OpenHandler.erase p env) ∧
    (OpenHandler.erase p env).pre (fun v last => (⟨v.type,last⟩ : Sequence.Result) = out) initial

/-- Interpret a saved stack by the dispatch implementation. -/
def lower (k : Stack (OpenFrame Op Answer) X Sequence.Value)
    (p : OpenHandler.Frames Op Answer E X) (env : E) :=
  EffectHandler.endpoint ((k.map OpenFrame.lower).interpret
    (V := EffectHandler.Tree Op Answer) Frame.run (OpenHandler.erase p env))

theorem stack_admission (k : Stack (OpenFrame Op Answer) X Sequence.Value)
    (p : OpenHandler.Frames Op Answer E X) (env : E) (initial : Sequence.State) :
    Admissible (plug k p) env initial out ↔
    OpenHandler.obligations (plug k p) env ∧
      ∃ b, lower k p env = some b ∧ Branch.check b initial = some out := by
  unfold Admissible lower
  rw [← SavedStack.erase_plug, closed_iff]
  constructor
  · rintro ⟨wf,allowed,⟨b,image⟩,post⟩
    have h := (OpenHandler.endpoint_admission _ _ _ image initial out).mpr ⟨allowed,post⟩
    exact ⟨allowed,b,image,Branch.check_iff.mpr ⟨wf,h.2⟩⟩
  · rintro ⟨allowed,b,image,check⟩
    obtain ⟨wf,typed⟩ := Branch.check_iff.mp check
    have ok := (OpenHandler.extract_iff ..).mpr ⟨allowed,image⟩
    have h := (OpenHandler.endpoint_admission _ _ _ image initial out).mp ⟨ok,typed⟩
    exact ⟨wf,allowed,⟨b,image⟩,h.2⟩

/-- A prefix can stop anywhere, including between cancellation and the
    last completion. The next poll is characterized for all replies. -/
theorem soundness {b : Branch.Program} {initial : Sequence.State}
    (ready : Ready slots code pc (start b initial) out)
    (driver : drive (table code) slots pc events = some dst)
    (host : replay loans ⟨initial.owned,{}⟩ events = some snapshot) :
    (∃ t, BranchExecution.Run loans (start b initial) events t ∧
      Ready slots code dst t out ∧ view t = snapshot ∧ BranchExecution.Owned loans t) ∧
    Partition initial.owned snapshot ∧ Lifetime.Safe loans snapshot.ledger ∧
    Lifetime.WellFormed snapshot.ledger ∧
    Progress loans slots (table code) dst snapshot out ∧
    dispatch (table code) pc (events.flatMap Event.replies) =
      some (dst,(events.flatMap Event.replies).length) := by
  obtain ⟨t,run,residual,rfl⟩ := reconstruct ready driver host
  have part := partition_run ready (Partition.start initial.owned) run
  obtain ⟨_,_,safe,wf,owned⟩ := BranchExecution.checked_execution_preserves ready.1 run
  exact ⟨⟨_,run,residual,rfl,owned⟩,part,safe,wf,progress residual part,erase_guards driver⟩

/-- Every admitted stack has an image. Its preorder layout is ready for
    the soundness theorem without a separate compiler-correctness premise. -/
theorem install {k : Stack (OpenFrame Op Answer) X Sequence.Value}
    {p : OpenHandler.Frames Op Answer E X} {env : E} {initial : Sequence.State}
    (typed : Admissible (plug k p) env initial out) (schema : fits slots initial.owned) :
    ∃ b, lower k p env = some b ∧ OpenHandler.extract (plug k p) env = some b ∧
      Ready slots (layout b 0) 0 (start b initial) out := by
  obtain ⟨allowed,b,image,good⟩ := (stack_admission k p env initial).mp typed
  exact ⟨b,image,(SavedStack.extract_iff ..).mpr ⟨allowed,image⟩,
    good,schema,Branch.matchCode_sound (layout_checked b)⟩

end Koto.Installed
