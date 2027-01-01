import Proof.KernelEntry
import Flow

/-! One private receipt claim per native ticket. A successful target
    admission lends the claim until its matching completion. A receipt
    debit retires that claim even when delivery has failed. -/
namespace Koto.Framed.Ticket
open Flow (Event Phase)
open Sequence (Resource)

inductive Claim where
  | held
  | lent (token : Nat)
  | retired

def claim : Phase → Claim
  | .active s => match s.flight with
    | none => .held
    | some (t,_) => .lent t
  | .paid _ => .retired
  | _ => .held

def transition (p : Claim) : Event → Claim → Prop
  | .submit t _ _, q => p = .held ∧ q = .lent t
  | .target t _, q => p = .lent t ∧ q = .held
  | .debit, q => p = .held ∧ q = .retired
  | _, q => q = p

theorem project_step {h p e q} (ok : Flow.step h p e = some q) :
    transition (claim p) e (claim q) := by
  cases p <;> cases e <;> simp only [Flow.step] at ok <;> try contradiction
  all_goals repeat' first | split at ok | contradiction
  all_goals
    injection ok with result
    subst q
    simp_all [transition,claim]

/-- Key generations are proof indices local to a single ticket. No extra
    generation counter is needed in the generated sender. -/
abbrev History := List Lifetime.Key

def Fresh (xs : History) := ∀ key ∈ xs, key.generation ≤ xs.length

def record (xs : History) : Event → History
  | .submit t .. => ⟨t,xs.length+1⟩ :: xs
  | _ => xs

def packet (r : Resource) (n : Nat) : Event → List BranchExecution.Event
  | .submit t .. => [.host (.admit ⟨t,n+1⟩)]
  | .target t _ => [.host (.cqe ⟨t,n⟩ false)]
  | .debit => [.poll (.release r) ⟨⟨0,.ok⟩,false⟩]
  | _ => []

def project (r : Resource) : Nat → List Event → List BranchExecution.Event
  | _, [] => []
  | n, e :: es => packet r n e ++ project r (n + e.start) es

def receipt (r : Resource) : Branch.Program := .seq (.release r) (.pure .unit)
def borrowed (r : Resource) : Lifetime.Loans := fun _ => [r]

def state (r : Resource) (xs : History) : Claim → BranchExecution.State
  | .held => ⟨⟨receipt r,⟨[r],none⟩⟩,{ issued := xs }⟩
  | .lent t => ⟨⟨receipt r,⟨[r],none⟩⟩,{ issued := xs, live := [⟨t,xs.length⟩] }⟩
  | .retired => ⟨⟨.pure .unit,⟨[],none⟩⟩,{ issued := xs, retired := [r] }⟩

variable {xs : History} {p q : Claim} {e : Event}

private theorem fresh_record (e : Event) (f : Fresh xs) : Fresh (record xs e) := by
  cases e with
  | submit =>
    intro key member
    rcases List.mem_cons.mp member with rfl | prev
    · exact Nat.le_refl _
    · exact Nat.le_succ_of_le (f key prev)
  | _ => exact f

theorem simulate_step (r : Resource) (f : Fresh xs) (ok : transition p e q) :
    BranchExecution.Run (borrowed r) (state r xs p) (packet r xs.length e)
      (state r (record xs e) q) := by
  cases e with
  | submit t off size =>
    obtain ⟨rfl,rfl⟩ := ok
    have fresh : (⟨t,xs.length+1⟩ : Lifetime.Key) ∉ xs :=
      fun mem => (Nat.not_succ_le_self _) (f _ mem)
    exact .cons (.host (by simp [Execution.HostAllowed,borrowed])
      (.admit fresh (by simp))) .nil
  | target t n =>
    obtain ⟨rfl,rfl⟩ := ok
    refine .cons (.host trivial (.cqe (by simp))) ?_
    simp [Lifetime.State.complete,state,record]
    exact .nil
  | debit =>
    obtain ⟨rfl,rfl⟩ := ok
    refine .cons (.commit (.release (by simp)) (.release (by simp [Lifetime.Clear]) (by simp))) ?_
    simp [state,record]
    exact .nil
  | _ => cases ok; exact .nil

private theorem join {loans s u t left right}
    (pre : BranchExecution.Run loans s left u) (post : BranchExecution.Run loans u right t) :
    BranchExecution.Run loans s (left ++ right) t := by
  induction pre with
  | nil => exact post
  | cons step _ ih => exact .cons step (ih post)

theorem simulate (r : Resource) {h a b es} (f : Fresh xs) (ok : Flow.run h a es = some b) :
    BranchExecution.Run (borrowed r) (state r xs (claim a)) (project r xs.length es)
      (state r (es.foldl record xs) (claim b)) := by
  unfold Flow.run at ok
  induction es generalizing xs a with
  | nil =>
    cases Option.some.inj ok
    exact .nil
  | cons e es ih =>
    simp only [List.foldlM_cons] at ok
    obtain ⟨middle,first,last⟩ := Option.bind_eq_some_iff.mp ok
    have sub := ih (fresh_record e f) last
    have len : (record xs e).length = xs.length + e.start := by cases e <;> rfl
    rw [len] at sub
    exact join (simulate_step r f (project_step first)) sub

def code (r : Resource) : Branch.Code := Installed.layout (receipt r) 0

theorem installed (r : Resource) :
    Installed.Ready (fun _ => r.kind) (code r) 0 (state r [] .held) ⟨.unit,⟨[],none⟩⟩ := by
  refine ⟨Branch.check_iff.mpr ⟨by simp [state, Sequence.State.WF],
    .seq (.release (by simp)) (by simp; exact .pure)⟩,?_,Branch.matchCode_sound (Installed.layout_checked _)⟩
  simp [Installed.fits,Installed.view,state]

/-- Project any prefix, including those that stop with a live target.
    Neither the ledger nor the endpoint is assumed to accept the trace. -/
theorem refine_prefix (r : Resource) {h es p} (ok : Flow.run h .free es = some p) :
    let events := project r 0 es
    let last := state r (es.foldl record []) (claim p)
    Installed.replay (borrowed r) ⟨[r],{}⟩ events = some (Installed.view last) ∧
      Lifetime.Safe (borrowed r) last.lifetime ∧ Lifetime.WellFormed last.lifetime ∧
      Installed.Partition [r] (Installed.view last) ∧
      ∃ pc, Installed.drive (EndpointTarget.table (code r)) (fun _ => r.kind) 0 events = some pc ∧
        Installed.Progress (borrowed r) (fun _ => r.kind) (EndpointTarget.table (code r))
          pc (Installed.view last) ⟨.unit,⟨[],none⟩⟩ := by
  have run := simulate r (xs := []) (by simp [Fresh]) ok
  have ready := installed r
  obtain ⟨host,dst,move,_⟩ := Installed.project ready run
  obtain ⟨_,part,safe,wf,next,_⟩ := Installed.soundness
    (b := receipt r) (initial := ⟨[r],none⟩) ready move host
  exact ⟨host,safe,wf,part,dst,move,next⟩

/-- Loan clearance can precede a debit. A stop with an outstanding
    submission still excludes even a locally requested retirement. -/
theorem clear_iff (r : Resource) (xs : History) (p : Phase) :
    Lifetime.Clear (borrowed r) (state r xs (claim p)).lifetime r ↔ p.loan = 0 := by
  cases p with
  | active s =>
    cases eq : s.flight with
    | some pair => cases pair; simp [claim,eq,state,Lifetime.Clear,borrowed,Phase.loan]
    | none => simp [claim,eq,state,Lifetime.Clear,Phase.loan]
  | _ => simp [claim,state,Lifetime.Clear,Phase.loan]

/-- A successful replay of the owner's interleaved records implies a
    complete execution for each ticket, including unsuccessful deliveries.
    The sole committing instruction retires the private receipt. -/
theorem paid (r : Resource) {h failed trace k e}
    (ok : Flow.replay h failed trace) (seen : (k,e) ∈ trace) :
    let es := Flow.actions trace k
    let events := project r 0 es
    let final := state r (es.foldl record []) .retired
    BranchExecution.Run (borrowed r) (state r [] .held) events final ∧
    Installed.replay (borrowed r) ⟨[r],{}⟩ events = some (Installed.view final) ∧
    Installed.drive (EndpointTarget.table (code r)) (fun _ => r.kind) 0 events = some 1 ∧
    Lifetime.Safe (borrowed r) final.lifetime ∧ Lifetime.WellFormed final.lifetime := by
  obtain ⟨a,_,done⟩ := Flow.disposition ok seen
  have run := simulate r (xs := []) (by simp [Fresh]) done
  obtain ⟨host,safe,wf,_,_⟩ := refine_prefix r done
  obtain ⟨_,dst,drive,ready⟩ := Installed.project (installed r) run
  have rep : Branch.Represents (code r) dst (.pure .unit) := ready.2.2
  cases rep with
  | pure fetch =>
    have pos : dst = 1 := by
      match dst with
      | 0 => simp [code,Installed.layout,receipt] at fetch
      | 1 => rfl
      | _+2 => simp [code,Installed.layout,receipt] at fetch
    subst dst
    exact ⟨run,host,drive,safe,wf⟩


/-- The receipt has a single release followed by a return. Submission
    and completion are host events. The debit also reduces one bind. -/
def schedule (events : List BranchExecution.Event) : List (Kernel.Label Sequence.Value Unit) :=
  events.flatMap fun e => match e with
    | .host _ => [.io e]
    | .poll .. => [.io e,.silent]

def image (s : BranchExecution.State) : Kernel.Node Sequence.Value Unit :=
  let codec : Kernel.Codec Sequence.Value := ⟨id,fun _ _ h => h,fun v => v == .bool true⟩
  ⟨.active (Kernel.expand codec s.source.program),⟨(),0,0⟩,Installed.view s⟩

variable (P : Kernel.Program Sequence.Value) (g : Kernel.Gate Sequence.Value Unit)

private theorem execute_packet (r : Resource) (f : Fresh xs) (ok : transition p e q) :
    Kernel.execute P g (borrowed r) (image (state r xs p)) (schedule (packet r xs.length e)) =
      some (image (state r (record xs e) q)) := by
  have run := simulate_step r f ok
  cases e with
  | submit | target | debit =>
    obtain ⟨rfl,rfl⟩ := ok
    cases run with
    | cons step rest =>
      cases rest
      have obs := Installed.projects step
      simp only [schedule,packet,List.flatMap_cons,List.flatMap_nil,List.append_nil,
        Kernel.execute,Kernel.advance,image,obs,Option.map,Option.bind]
      first | rfl | simp [state,receipt,Kernel.expand,Kernel.inspect,guard]; rfl
  | _ => cases ok; rfl

private theorem execute_append {ls m n} (ok : Kernel.execute P g loans m ls = some n) (tail) :
    Kernel.execute P g loans m (ls ++ tail) = Kernel.execute P g loans n tail := by
  induction ls generalizing m with
  | nil => cases Option.some.inj ok; rfl
  | cons l ls ih =>
    rw [Kernel.execute] at ok
    obtain ⟨_,one,rest⟩ := Option.bind_eq_some_iff.mp ok
    rw [List.cons_append,Kernel.execute,one]; exact ih rest

/-- The schedule is computed from the recorded events, without an
    existential choice of source instructions. No answer or policy
    callback is needed to replay the physical receipt. -/
theorem execute_ticket (r : Resource) {h a b es} (f : Fresh xs) (ok : Flow.run h a es = some b) :
    Kernel.execute P g (borrowed r) (image (state r xs (claim a)))
        (schedule (project r xs.length es)) =
      some (image (state r (es.foldl record xs) (claim b))) := by
  unfold Flow.run at ok
  induction es generalizing xs a with
  | nil => cases Option.some.inj ok; rfl
  | cons e es ih =>
    simp only [List.foldlM_cons] at ok
    obtain ⟨middle,first,last⟩ := Option.bind_eq_some_iff.mp ok
    have sub := ih (fresh_record e f) last
    have len : (record xs e).length = xs.length + e.start := by cases e <;> rfl
    rw [len] at sub
    have append : ∀ a b, schedule (a ++ b) = schedule a ++ schedule b :=
      fun _ _ => List.flatMap_append
    rw [project,append,execute_append P g (execute_packet P g r f (project_step first))]
    exact sub

def SafeCuts (header : Nat) (trace : Flow.Trace) : Prop :=
  ∀ k e, (k,e) ∈ trace → ∀ pre post : Flow.Trace, trace = pre ++ post →
    ∀ r : Resource, ∃ p,
      let es := Flow.actions pre k
      let events := project r 0 es
      let last := state r (es.foldl record []) (claim p)
      Flow.run header .free es = some p ∧
      Installed.replay (borrowed r) ⟨[r],{}⟩ events = some (Installed.view last) ∧
      Lifetime.Safe (borrowed r) last.lifetime ∧
      (Lifetime.Clear (borrowed r) last.lifetime r ↔ p.loan = 0) ∧
      Installed.Partition [r] (Installed.view last) ∧
      ∀ P g, Kernel.execute P g (borrowed r) (image (state r [] .held)) (schedule events) =
        some (image last)

theorem every_cut {header failed trace} (ok : Flow.replay header failed trace) :
    SafeCuts header trace := by
  rintro k e seen pre post rfl r
  obtain ⟨_,_,full⟩ := Flow.disposition ok seen
  have append : Flow.actions (pre ++ post) k = Flow.actions pre k ++ Flow.actions post k := by
    simp [Flow.actions,List.filter_append]
  rw [append,Flow.run,List.foldlM_append] at full
  obtain ⟨p,first,_⟩ := Option.bind_eq_some_iff.mp full
  have prefixRun : Flow.run header .free (Flow.actions pre k) = some p := first
  obtain ⟨host,safe,_,part,_⟩ := refine_prefix r prefixRun
  exact ⟨p,prefixRun,host,safe,clear_iff r _ _,part,
    fun P g => execute_ticket P g r (xs := []) (by simp [Fresh]) prefixRun⟩

theorem player {h expected failed trace} (ok : Flow.check h expected failed trace) :
    SafeCuts h trace :=
  every_cut (Bool.and_eq_true_iff.mp ok).2

#print axioms refine_prefix
#print axioms clear_iff
#print axioms paid
#print axioms every_cut
end Koto.Framed.Ticket
