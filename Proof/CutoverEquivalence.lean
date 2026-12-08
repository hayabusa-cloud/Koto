import Proof.Cutover

/-! The least information needed for future physical-event observations at
    a fixed typed endpoint where a progress-bearing wait is possible. -/
namespace Koto.Cutover
open Lifetime (Loans)
open BranchExecution (Event advance execute)

def SameObservations (l : Loans) (u : Cutover.State) (r : Loans) (v : Cutover.State) :=
  ∀ packets events, (∃ last, Run l u packets events last) ↔ (∃ last, Run r v packets events last)

private def Suffixes (l r : Loans) (s : BranchExecution.State) :=
  ∀ es, execute l s es = execute r s es

private theorem first (h : Suffixes l r s) (e : Event) : advance l s e = advance r s e := by
  simpa [execute] using h [e]

private theorem residual (h : Suffixes l r s) (r₀ : BranchExecution.Run l s es s') : Suffixes l r s' := by
  induction r₀ with
  | nil => exact h
  | @cons s e mid es last head tail ih =>
    apply ih
    intro future
    have ok := BranchExecution.advance_iff.mpr head
    have next : advance r s e = some mid := (first h e).symm.trans ok
    simpa [execute,ok,next] using h (e :: future)

private theorem delivery (h : Suffixes l r s.endpoint) (p : Packet) : deliver l s p = deliver r s p := by
  cases p with
  | take => rfl
  | host e => simp only [deliver,first h]
  | poll t a x => simp only [deliver,first h]

private theorem transport (h : Suffixes l r s.endpoint) (run : Run l s packets events last) :
    Run r s packets events last := by
  induction run with
  | nil => exact .nil
  | @cons s pkt mid out packets events last one _ ih =>
    have src : BranchExecution.Run l s.endpoint out.toList mid.endpoint := by
      simpa only [List.append_nil] using (Cutover.projection (Cutover.Run.cons one .nil)).1
    exact .cons ((delivery h pkt).symm.trans one) (ih (residual h src))

theorem physical_of_observations (h : SameObservations l ⟨s,t⟩ r ⟨s,u⟩) :
    ∀ es, (execute l s es).isSome = (execute r s es).isSome := by
  have liftRun {a b : Loans} {c d : Nat} (eq : SameObservations a ⟨s,c⟩ b ⟨s,d⟩)
      {es : List Event} (ok : (execute a s es).isSome = true) : (execute b s es).isSome = true := by
    obtain ⟨last,run⟩ := Option.isSome_iff_exists.mp ok
    obtain ⟨packets,ticket,witness⟩ := Cutover.complete (BranchExecution.execute_iff.mp run) c
    obtain ⟨_,other⟩ := (eq packets es).mp ⟨_,witness⟩
    exact Option.isSome_iff_exists.mpr ⟨_,BranchExecution.execute_iff.mpr (Cutover.projection other).1⟩
  intro es
  exact Bool.eq_iff_iff.mpr ⟨liftRun h,liftRun (fun ps xs => (h ps xs).symm)⟩

private theorem older {l r : Loans} {a : Sequence.Action} {reply : Branch.Reply}
    (wait : advance l st (.poll a reply) = some st)
    (h : SameObservations l ⟨st,t⟩ r ⟨st,u⟩) (lt : t < u) : False := by
  let pkt := Packet.poll t a reply
  have one : deliver l ⟨st,t⟩ pkt = some (⟨st,t+1⟩,some (.poll a reply)) := by simp [pkt,deliver,wait]
  have left : Run l ⟨st,t⟩ [pkt] [.poll a reply] ⟨st,t+1⟩ := .cons one .nil
  obtain ⟨last,right⟩ := (h _ _).mp ⟨_,left⟩
  have stale : deliver r ⟨st,u⟩ pkt = some (⟨st,u⟩,none) := by simp [pkt,deliver,lt]
  generalize hp : [pkt] = ps at right
  generalize he : [Event.poll a reply] = es at right
  cases right with
  | nil => cases hp
  | cons head rest =>
    cases hp
    rw [stale] at head
    cases head
    cases rest
    simp at he

theorem tickets_of_observations (h : SameObservations l ⟨st,t⟩ r ⟨st,u⟩)
    (leftWait : advance l st (.poll a reply) = some st)
    (rightWait : advance r st (.poll a reply) = some st) : t = u :=
  Nat.le_antisymm (Nat.le_of_not_gt (older rightWait (fun ps xs => (h ps xs).symm)))
                   (Nat.le_of_not_gt (older leftWait h))

/-- A recovery test specifies only the delivered packets and their visible
    physical events. It cannot inspect the hidden loan list, ticket, or PC.
    Terminal reports for distinct keys are independently schedulable. -/
theorem observations_iff (left right : Loans) (typed : Branch.Typed p s out) (wf : s.WF)
    (ok : LoanFrontier.Available s ledger) (distinct : ledger.live.Nodup)
    (fresh : ∀ k, k ∉ ledger.issued → left k = right k)
    (wait : ∀ l : Loans, advance l ⟨⟨p,s⟩,ledger⟩ (.poll a reply) = some ⟨⟨p,s⟩,ledger⟩) :
    SameObservations left ⟨⟨⟨p,s⟩,ledger⟩,t⟩ right ⟨⟨⟨p,s⟩,ledger⟩,u⟩ ↔
      t = u ∧ ∀ k ∈ ledger.live, ∀ r, r ∈ LoanFrontier.frontier (left k) p ↔
                                      r ∈ LoanFrontier.frontier (right k) p := by
  constructor
  · intro h
    exact ⟨tickets_of_observations h (wait left) (wait right),
      (LoanFrontier.exact left right typed wf ok distinct fresh).mp (physical_of_observations h)⟩
  · rintro ⟨rfl,rows⟩
    have eq : Suffixes left right ⟨⟨p,s⟩,ledger⟩ := by
      intro es
      apply Option.ext
      intro last
      simpa only [BranchExecution.execute_iff] using
        (LoanFrontier.run_iff (es:=es) (last:=last) ⟨⟨p,s⟩,ledger⟩ rows fresh)
    intro packets events
    exact ⟨fun ⟨last,run⟩ => ⟨last,transport eq run⟩,
           fun ⟨last,run⟩ => ⟨last,transport (fun es => (eq es).symm) run⟩⟩

end Koto.Cutover
