import Proof.Cutover
import Proof.RetryEntry

/-! Retry allowances at the surviving custodian. A successful source poll ends
    the pending action. Only accepted noncommitting polls spend its allowance. -/
namespace Koto.Cutover.Progress

open BranchExecution (Event)
open Sequence (Observation pollBudget)

def observations (events : List Event) : List Observation :=
  (events.flatMap Event.replies).map Branch.Reply.observation

theorem observations_append (xs ys : List Event) :
    observations (xs ++ ys) = observations xs ++ observations ys := by
  simp [observations]

theorem observations_embed (es : List Execution.Event) :
    observations (es.map BranchExecution.embedEvent) = es.flatMap Execution.Event.observations := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp [observations,BranchExecution.observations_embed] at ih ⊢
    exact ih

def Pending (events : List Event) : Prop := ∀ o ∈ observations events, o.control ≠ .ok

private theorem only_waits {os : List Observation} (waits : ∀ o ∈ os, o.control ≠ .ok)
    (limit credit left : Nat) : pollBudget limit credit os = some left ↔ os.length + left = credit := by
  induction os generalizing credit with
  | nil => simp [pollBudget,eq_comm]
  | cons o os ih =>
    have first := waits o List.mem_cons_self
    have tail := ih (fun x mem => waits x (List.mem_cons_of_mem o mem))
    cases credit with
    | zero => simp [pollBudget,first]
    | succ k => simp only [pollBudget,ite_eq_right first,Nat.succ_ne_zero,↓reduceIte,Nat.add_one_sub_one,
                            List.length_cons]
                rw [tail]
                omega

theorem remaining (before : pollBudget limit limit (observations past) = some credit)
    (pending : Pending future) (left : Nat) :
    pollBudget limit limit (observations (past ++ future)) = some left ↔
      (observations future).length + left = credit := by
  rw [observations_append,Sequence.pollBudget_append,before]
  exact only_waits pending limit credit left

private theorem append (first : Run loans start ps xs cut) (tail : Run loans cut qs ys last) :
    Run loans start (ps++qs) (xs++ys) last := by
  induction first with
  | nil => exact tail
  | cons head _ ih => simpa [List.append_assoc] using Run.cons head (ih tail)

theorem scheduled_suffix
    (checked : replay loans past ⟨start,0⟩ 0 {} cmds = some (cut,past.length,counts))
    (before : pollBudget limit limit (observations past) = some credit)
    (later : Run loans cut packets future last) (pending : Pending future) :
    ∃ ps, decodePackets past cmds = some ps ∧ Run loans ⟨start,0⟩ (ps++packets) (past++future) last ∧
      ∀ left, pollBudget limit limit (observations (past++future)) = some left ↔
        (observations future).length + left = credit := by
  obtain ⟨ps,decoded,pre,_⟩ := checked_packets checked
  exact ⟨ps,decoded,append pre later,remaining before pending⟩

/-- A committing poll starts a different pending-action window. Host reports,
    fresh grants, stale tickets and refused attempts have zero polling cost. -/
def charge : Option Event → Option Nat
  | some (.poll _ r) => if r.observation.control = .ok then none else some 1
  | _ => some 0

private theorem charge_spec (h : charge out = some c) :
    Pending out.toList ∧ (observations out.toList).length = c := by
  cases out with
  | none => cases h; exact ⟨by simp [Pending,observations],rfl⟩
  | some e =>
    cases e with
    | host => cases h; exact ⟨by simp [Pending,observations,Event.replies],rfl⟩
    | poll a r =>
      by_cases commit : r.observation.control = .ok
      · simp [charge,commit] at h
      · simp [charge,commit] at h
        subst c
        exact ⟨by simpa [Pending,observations,Event.replies] using commit,rfl⟩

/-- Each host-policy edge and its cost must match the physical result of
    delivering this packet at the current ticket. -/
inductive Window (loans : Lifetime.Loans) (policy : RetryPolicy.Policy S) :
    State → S → List Packet → List Event → State → S → Prop where
  | stop : Window loans policy s x [] [] s x
  | step : deliver loans s p = some (t,out) → charge out = some c → policy x c y →
      Window loans policy t y ps es last z →
      Window loans policy s x (p::ps) (out.toList++es) last z

theorem Window.project (window : Window loans policy s x ps es t y) :
    Run loans s ps es t ∧ Pending es ∧
      RetryPolicy.Path policy x ps.length (observations es).length y := by
  induction window with
  | stop => exact ⟨.nil,by simp [Pending,observations],.stop⟩
  | step one cost edge _ ih =>
    obtain ⟨run,pending,path⟩ := ih
    obtain ⟨head,len⟩ := charge_spec cost
    refine ⟨.cons one run,?_,?_⟩
    · intro o mem
      rw [observations_append,List.mem_append] at mem
      exact mem.elim (head o) (pending o)
    · rw [observations_append,List.length_append,len]
      exact .next edge path

def Fits (loans : Lifetime.Loans) (s : State) (moves : RetryPolicy.Policy S) (x : S)
    (past : List Event) (limit : Nat) : Prop :=
  ∀ ⦃ps es t y⦄, Window loans moves s x ps es t y →
    (pollBudget limit limit (observations (past++es))).isSome = true

/-- An overapproximating host graph suffices for the upper bound. -/
theorem fits_of_bound (before : pollBudget limit limit (observations past) = some credit)
    (bound : RetryPolicy.Respects moves h) (enough : h x ≤ credit) : Fits loans s moves x past limit := by
  intro ps es t y window
  obtain ⟨_,pending,path⟩ := window.project
  have used := path.budget bound
  apply Option.isSome_iff_exists.mpr
  exact ⟨credit - (observations es).length,(remaining before pending _).mpr (by omega)⟩

/-- Necessity needs one actual ticketed execution attaining this entry's
    calculated maximum. Other paths in the host model may be overapproximations. -/
theorem finite_policy_iff {g : RetryPolicy.Graph n} {h : Vector Nat n}
    (before : pollBudget limit limit (observations past) = some credit)
    (inferred : RetryPolicy.infer g = some h)
    (attained : ∃ ps es t y, Window loans (RetryPolicy.edges g) s x ps es t y ∧
      (observations es).length = h[x]) :
    Fits loans s (RetryPolicy.edges g) x past limit ↔ h[x] ≤ credit := by
  constructor
  · intro fits
    obtain ⟨_,_,_,_,w,len⟩ := attained
    obtain ⟨k,accepted⟩ := Option.isSome_iff_exists.mp (fits w)
    have total := (remaining before w.project.2.1 k).mp accepted
    omega
  · exact fits_of_bound before ((RetryPolicy.infer_iff _ _).mp inferred).respects

/-- A policy over packet costs may distinguish grants and waits by their
    charges. One delivery emits at most one source observation. -/
def perPacket (g : RetryPolicy.Graph n) : Bool :=
  (List.finRange n).all fun x => (g x).all fun e => e.1 ≤ 1

theorem perPacket_iff (g : RetryPolicy.Graph n) :
    perPacket g = true ↔ ∀ ⦃x c y⦄, RetryPolicy.edges g x c y → c ≤ 1 := by
  simp only [perPacket,List.all_eq_true,List.mem_finRange,true_implies,decide_eq_true_eq]
  exact ⟨fun single x c y e => single x (c,y) e,fun single x ⟨_,_⟩ e => single e⟩

private def waitReply : Branch.Reply := ⟨⟨0,.wouldBlock⟩,false⟩

private theorem offered_wait (loans : Lifetime.Loans) (st : BranchExecution.State)
    (active : st.source.program.depth ≠ 0) :
    ∃ a, BranchExecution.advance loans st (.poll a waitReply) = some st := by
  rcases st with ⟨⟨p,s⟩,life⟩
  cases p with
  | pure => exact (active rfl).elim
  | seq a p => exact ⟨a,by simp [BranchExecution.advance,waitReply]⟩
  | receive => exact ⟨.recv .bool,rfl⟩

/-- In the packet-cost model a grant realizes zero and an accepted wait
    realizes one. Every witness keeps the same endpoint and physical loans. -/
theorem realize_path (single : ∀ ⦃x c y⦄, moves x c y → c ≤ 1)
    (active : st.source.program.depth ≠ 0) (path : RetryPolicy.Path moves x len cost y)
    (ticket : Nat) :
    ∃ ps es, Window loans moves ⟨st,ticket⟩ x ps es ⟨st,ticket+len⟩ y ∧
      (observations es).length = cost := by
  obtain ⟨a,waits⟩ := offered_wait loans st active
  induction path generalizing ticket with
  | stop => exact ⟨[],[],.stop,rfl⟩
  | @next x c y len cost z edge _ ih =>
    obtain ⟨ps,es,tail,used⟩ := ih (ticket+1)
    rw [show ticket+1+len = ticket+(len+1) by omega] at tail
    have le := single edge
    cases c with
    | zero =>
      exact ⟨_,_,.step (p := .take) (out := none) rfl rfl edge tail,by simpa using used⟩
    | succ c =>
      have zero : c = 0 := by omega
      subst c
      have one : deliver loans ⟨st,ticket⟩ (.poll ticket a waitReply) =
          some (⟨st,ticket+1⟩,some (.poll a waitReply)) := by simp [deliver,waits]
      refine ⟨_,_,.step one rfl edge tail,?_⟩
      rw [observations_append,List.length_append,used]
      rfl

private theorem returned_replies (run : Branch.Run c rs last) (atReturn : c.program = .pure v) :
    rs = [] := by
  cases run with
  | nil => rfl
  | cons step _ =>
    cases step with
    | commit => contradiction
    | receive => contradiction
    | wait active _ => exact (active _ atReturn).elim

/-- After return, the custodian may continue receiving packets and physical
    reports. Its source can spend no further polling credit. -/
theorem fits_at_return (before : pollBudget limit limit (observations past) = some credit)
    (done : s.endpoint.source.program.depth = 0) : Fits loans s moves x past limit := by
  obtain ⟨v,returned⟩ := Branch.Program.depth_zero.mp done
  intro ps es t y w
  have rs := returned_replies (projection w.project.1).1.source_run returned
  rw [observations_append,show observations es = [] by simp [observations,rs],List.append_nil,before]
  rfl

/-- This entry test also applies when other host states have unbounded cost. -/
theorem paths_iff (before : pollBudget limit limit (observations past) = some credit)
    (single : ∀ ⦃x c y⦄, moves x c y → c ≤ 1) :
    Fits loans s moves x past limit ↔ s.endpoint.source.program.depth = 0 ∨
      ∀ ⦃len cost y⦄, RetryPolicy.Path moves x len cost y → cost ≤ credit := by
  constructor
  · intro fits
    by_cases done : s.endpoint.source.program.depth = 0
    · exact Or.inl done
    apply Or.inr
    intro len cost y path
    obtain ⟨_,es,w,used⟩ := realize_path (loans := loans) single done path s.ticket
    obtain ⟨k,ok⟩ := Option.isSome_iff_exists.mp (fits w)
    have count := (remaining before w.project.2.1 k).mp ok
    omega
  · rintro (done | bound)
    · exact fits_at_return before done
    · intro ps es t y w
      obtain ⟨_,pending,path⟩ := w.project
      have count := bound path
      exact Option.isSome_iff_exists.mpr
        ⟨credit - (observations es).length,(remaining before pending _).mpr (by omega)⟩

/-- A bounded finite policy supplies its sharp remaining cost by computation. -/
theorem install_iff {g : RetryPolicy.Graph n} {h : Vector Nat n}
    (before : pollBudget limit limit (observations past) = some credit)
    (single : perPacket g = true) (inferred : RetryPolicy.infer g = some h) :
    Fits loans s (RetryPolicy.edges g) x past limit ↔
      s.endpoint.source.program.depth = 0 ∨ h[x] ≤ credit := by
  rw [paths_iff before ((perPacket_iff g).mp single)]
  have exactHeight := (RetryPolicy.infer_iff _ _).mp inferred
  obtain ⟨_,_,longest⟩ := exactHeight.attainable x
  exact or_congr_right ⟨fun bound => bound longest,
    fun enough _ _ _ path => Nat.le_trans (exactHeight.bound path) enough⟩

/-- Greatest additional wait count before the next committing poll. -/
def additional? (s : State) (g : RetryPolicy.Graph n) (entry : Fin n) : Option Nat :=
  if s.endpoint.source.program.depth = 0 then some 0 else RetryPolicy.allowance? g entry

theorem additional_fits (before : Sequence.pollBudget limit limit (observations past) = some credit)
    (single : perPacket g = true) :
    (additional? s g x).any (· ≤ credit) = true ↔ Fits loans s (RetryPolicy.edges g) x past limit := by
  rw [paths_iff before ((perPacket_iff g).mp single)]
  by_cases done : s.endpoint.source.program.depth = 0 <;> simp [additional?,done,RetryPolicy.within_iff]

/-- Check a proposed entry at this cut. None identifies a malformed packet
    weight. For a valid graph the answer includes unbounded entries. -/
def checkPolicy (s : State) (credit : Nat) (g : RetryPolicy.Graph n) (x : Fin n) : Option Bool :=
  if perPacket g then
    some ((additional? s g x).any (· ≤ credit))
  else none

theorem checkPolicy_iff (before : pollBudget limit limit (observations past) = some credit)
    (single : perPacket g = true) :
    checkPolicy s credit g x = some true ↔ Fits loans s (RetryPolicy.edges g) x past limit := by
  simpa [checkPolicy,single] using additional_fits before single

theorem checkPolicy_none (s : State) (credit : Nat) (g : RetryPolicy.Graph n) (x : Fin n) :
    checkPolicy s credit g x = none ↔ perPacket g = false := by
  cases h : perPacket g <;> simp [checkPolicy,h]

end Koto.Cutover.Progress
