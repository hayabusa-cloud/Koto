-- Appended to the native companion after the reservation ledger.
-- The runtime can dispatch several completions between two output events.
namespace Routing
open Koto.Framed.Flow

inductive Kind where
  | connect | recv | send | cancel (target : Nat)
  deriving DecidableEq

inductive Action where
  | enable | retire | unpin
  | issue (token : Nat) (op : Kind)
  | finish (token : Nat) (op : Kind)
  deriving DecidableEq

structure Mark where
  cursor : Nat
  lane : Lane
  action : Action
  deriving DecidableEq

structure Request where
  token : Nat
  lane : Lane
  op : Kind
  deriving DecidableEq

structure Owner where
  cursor : Nat := 0
  enabled : List Lane := []
  live : List Request := []

-- A completed target may still be named by a live cancellation.
def Owner.fresh (s : Owner) (t : Nat) : Bool :=
  s.live.all fun r => r.token != t && r.op != .cancel t

def Owner.canIssue (s : Owner) (l : Lane) : Kind → Bool
  | .cancel t =>
    (s.live.any fun r => r.token == t && r.lane == l && match r.op with
      | .cancel _ => false
      | _ => true) && !s.live.any (·.op == .cancel t)
  | _ => true

def Action.output : Action → Bool
  | .issue _ .send | .finish _ .send => true
  | _ => false

def Owner.idle (s : Owner) (l : Lane) := s.live.all (·.lane != l)

def Owner.allows (s : Owner) (l : Lane) : Action → Bool
  | .enable => !s.enabled.contains l
  | .retire => s.idle l && s.enabled.contains l
  | .unpin => s.idle l && !s.enabled.contains l
  | .issue t op => s.enabled.contains l && s.fresh t && s.canIssue l op
  | .finish t op => s.live.contains ⟨t,l,op⟩

def advance (s : Owner) (m : Mark) : Option Owner := do
  if s.cursor > m.cursor || !s.allows m.lane m.action then failure
  let next := {s with cursor := if m.action.output then m.cursor + 1 else m.cursor}
  return match m.action with
    | .enable => {next with enabled := m.lane :: s.enabled}
    | .retire => {next with enabled := s.enabled.erase m.lane}
    | .unpin => next
    | .issue t op => {next with live := ⟨t,m.lane,op⟩ :: s.live}
    | .finish t op => {next with live := s.live.erase ⟨t,m.lane,op⟩}

def sends (xs : Trace) : List Mark :=
  xs.zipIdx.filterMap fun ((k,e),i) => match e with
    | .submit t .. => some ⟨i,k.lane,.issue t .send⟩
    | .target t _ => some ⟨i,k.lane,.finish t .send⟩
    | _ => none

def controls (cs : List Change) : List Mark :=
  cs.filterMap fun c => match c.purpose, c.booked with
    | .control, b => some ⟨c.cursor,c.ticket.lane,if b then .enable else .retire⟩
    | .input, false => some ⟨c.cursor,c.ticket.lane,.unpin⟩
    | _, _ => none

def Action.capacity : Action → Bool
  | .enable | .retire | .unpin => true
  | _ => false

def agrees (xs : Trace) (cs : List Change) (ms : List Mark) : Bool :=
  ms.filter (·.action.output) == sends xs && ms.filter (·.action.capacity) == controls cs

def valid (ms : List Mark) : Bool :=
  (ms.foldlM advance {}).any fun s => s.live.isEmpty && s.enabled.isEmpty

-- Inspect the owner's actual route table on both sides of replacement.
-- Its iteration order need not agree with the order of submissions.
structure Cut where
  index : Nat
  prior : List Request
  later : List Request

def atHandoff (ms : List Mark) (cut : Cut) : Bool :=
  decide (cut.index ≤ ms.length) && ((ms.take cut.index).foldlM advance {}).any fun s =>
    decide (cut.prior.Perm s.live ∧ cut.later.Perm s.live)

def check (peak : Nat) (xs : Trace) (cs : List Change) (ms : List Mark) (cut : Cut) : Bool :=
  charged peak xs cs && agrees xs cs ms && valid ms && atHandoff ms cut

private theorem before {pre post m} (ok : valid (pre ++ m :: post)) :
    ∃ s, pre.foldlM advance {} = some s ∧ s.allows m.lane m.action := by
  rw [valid,List.foldlM_append] at ok
  cases h : pre.foldlM advance {} with
  | none => simp [h] at ok
  | some s =>
    refine ⟨s,rfl,?_⟩
    by_cases a : s.allows m.lane m.action
    · exact a
    · have dead : advance s m = none := by simp [advance,a]
      simp [h,dead] at ok

/-- Input and control returns require every route for this generation to
    be gone, even if the final send has already produced its notice. -/
theorem retirement {pre post i l a} (ok : valid (pre ++ ⟨i,l,a⟩ :: post))
    (out : a = .retire ∨ a = .unpin) :
    ∃ s, pre.foldlM advance {} = some s ∧ ∀ r ∈ s.live, r.lane ≠ l := by
  obtain ⟨s,h,ready⟩ := before ok
  have idle : s.idle l := by
    rcases out with rfl | rfl <;> exact (Bool.and_eq_true_iff.mp ready).1
  exact ⟨s,h,fun r mem => by simpa using List.all_eq_true.mp idle r mem⟩

theorem issue {pre post i l t op} (ok : valid (pre ++ ⟨i,l,.issue t op⟩ :: post)) :
    ∃ s, pre.foldlM advance {} = some s ∧ l ∈ s.enabled ∧
      ∀ r ∈ s.live, r.token ≠ t ∧ r.op ≠ .cancel t := by
  obtain ⟨s,h,allowed⟩ := before ok
  have pair := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp allowed).1)
  exact ⟨s,h,by simpa using pair.1,
    fun r mem => by simpa using List.all_eq_true.mp pair.2 r mem⟩

theorem finish {pre post i l t op} (ok : valid (pre ++ ⟨i,l,.finish t op⟩ :: post)) :
    ∃ s, pre.foldlM advance {} = some s ∧ Request.mk t l op ∈ s.live := by
  obtain ⟨s,h,allowed⟩ := before ok
  exact ⟨s,h,by simpa [Owner.allows] using allowed⟩

def Keeps (r : Request) (m : Mark) : Prop :=
  match m.action with
  | .retire | .unpin => m.lane ≠ r.lane
  | .issue t _ => t ≠ r.token
  | .finish t op => r ≠ ⟨t,m.lane,op⟩
  | .enable => True

inductive Answered (r : Request) : List Mark → Prop where
  | now (i ms) : Answered r (⟨i,r.lane,.finish r.token r.op⟩ :: ms)
  | next {m ms} : Keeps r m → Answered r ms → Answered r (m :: ms)

private theorem owed {s last : Owner} {r : Request} {ms : List Mark}
    (live : r ∈ s.live) (drain : ms.foldlM advance s = some last)
    (empty : last.live = []) : Answered r ms := by
  induction ms generalizing s with
  | nil => simp at drain; simp [drain,empty] at live
  | cons m ms ih =>
    obtain ⟨i,l,a⟩ := m
    rw [List.foldlM_cons] at drain
    cases step : advance s ⟨i,l,a⟩ with
    | none => simp [step] at drain
    | some u =>
      have rest : ms.foldlM advance u = some last := by simpa [step] using drain
      have continueWith : r ∈ u.live → Answered r ms := fun h => ih h rest
      simp only [advance] at step
      split at step
      · contradiction
      · rename_i ok
        simp only [Bool.or_eq_true, not_or] at ok
        have allowed : s.allows l a := by simpa using ok.2
        have closed (idle : s.idle l) : l ≠ r.lane :=
          Ne.symm (by simpa using List.all_eq_true.mp idle r live)
        cases a <;> simp only [pure, Option.some.injEq] at step <;> subst u
        · exact .next trivial (continueWith live)
        · exact .next (closed (Bool.and_eq_true_iff.mp allowed).1) (continueWith live)
        · exact .next (closed (Bool.and_eq_true_iff.mp allowed).1) (continueWith live)
        · have fresh := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp allowed).1).2
          have ne := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp fresh r live)).1
          exact .next (Ne.symm (by simpa using ne)) (continueWith (List.mem_cons_of_mem _ live))
        · rename_i t op
          by_cases eq : r = ⟨t,l,op⟩
          · subst r; exact .now _ _
          · exact .next eq (continueWith ((List.mem_erase_of_ne eq).mpr live))

/-- Every request at either snapshot must finish in the suffix, before
    its token is reused or its connection reservations are returned. -/
theorem inherited {ms cut r} (ok : valid ms) (atCut : atHandoff ms cut)
    (held : r ∈ cut.prior ∨ r ∈ cut.later) : Answered r (ms.drop cut.index) := by
  obtain ⟨s,first,same⟩ := (Option.any_eq_true _ _).mp (Bool.and_eq_true_iff.mp atCut).2
  have perms := of_decide_eq_true same
  have mem := held.elim perms.1.mem_iff.mp perms.2.mem_iff.mp
  obtain ⟨last,run,done⟩ := (Option.any_eq_true _ _).mp ok
  rw [← List.take_append_drop cut.index ms,List.foldlM_append,first] at run
  exact owed mem run (by simpa using (Bool.and_eq_true_iff.mp done).1)

#print axioms inherited

-- The order is intentionally independent of the order on any live run.
-- A pending cancel keeps the target identity even after its completion.
theorem cancellationOrder :
    let m := fun a => Mark.mk 0 (0,1) a
    let start : List Action := [.enable,.issue 1 .recv,.issue 2 (.cancel 1)]
    let target := Action.finish 1 .recv
    let control := Action.finish 2 (.cancel 1)
    let close : List Action := [.retire,.unpin]
    let accepts := fun xs => valid ((start ++ xs ++ close).map m)
    accepts [control,target] ∧ accepts [target,control] ∧
    accepts [control] = false ∧ accepts [target] = false ∧
    accepts [target,.issue 1 .recv,.finish 1 .recv,control] = false ∧
    accepts [target,control,.issue 1 .recv,.finish 1 .recv] := by decide +kernel

#print axioms cancellationOrder
#print axioms retirement
#print axioms issue
#print axioms finish
end Routing
