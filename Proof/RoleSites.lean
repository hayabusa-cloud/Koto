import Proof.RoleKernel
import Proof.KernelSites
import Proof.Service

/-! A checked role can be replayed from two histories without a shared
    poll counter. Keep successful releases in both histories. -/
namespace Koto.Role.Sites
open BranchExecution (Event)
open Installed (Slots Host)
open EndpointTarget (table)
open Kernel.Sites (Receipt release settle)
open Independent (Merge actions reports)

abbrev Call := Sequence.Action × Branch.Reply
abbrev Input := Call ⊕ Lifetime.Event
def signal (c : Call) := release c.1 c.2

def encode : Event → Input
  | .host e => .inr e
  | .poll a r => .inl (a,r)

def decode : Input → Event
  | .inl c => .poll c.1 c.2
  | .inr e => .host e

def calls (es : List Event) := actions (es.map encode)
def receipts (es : List Event) := reports signal (es.map encode)

theorem compatible (cs : List Call) (os : List Receipt) :
    (∃ es, calls es = cs ∧ receipts es = os) ↔
      cs.filterMap signal = os.filterMap Sum.getRight? := by
  rw [← Independent.compatible]
  constructor
  · rintro ⟨es,rfl,rfl⟩
    exact ⟨_,Independent.projections ..⟩
  · rintro ⟨es,order⟩
    have eq : (es.map decode).map encode = es := by
      rw [List.map_map,show encode ∘ decode = id by
        funext e; cases e <;> rfl,List.map_id]
    exact ⟨es.map decode,by rw [calls,eq]; exact order.unique.1,
      by rw [receipts,eq]; exact order.unique.2⟩

variable {s : Spec} {g : Branch.Code} {entries : Entries} {slots : Slots}
  {loans : Lifetime.Loans} {i j : Nat} {h k : Host} {es fs : List Event}

def poll (g : Branch.Code) (slots : Slots) (i : Nat) (c : Call) :=
  Installed.next (table g) slots i (.poll c.1 c.2)

theorem control (g : Branch.Code) (slots : Slots) (i : Nat) (es : List Event) :
    Installed.drive (table g) slots i es = Independent.run (poll g slots) i (calls es) := by
  induction es generalizing i with
  | nil => rfl
  | cons e es ih =>
    cases e with
    | host => exact ih i
    | poll a r =>
      rw [show calls (.poll a r :: es) = (a,r) :: calls es from rfl]
      simp only [Installed.drive,Independent.run,poll,ih]

theorem owner (loans : Lifetime.Loans) (h : Host) (es : List Event) :
    Installed.replay loans h es = Independent.run (settle loans) h (receipts es) := by
  induction es generalizing h with
  | nil => rfl
  | cons e es ih =>
    cases e with
    | host e =>
      rw [show receipts (.host e :: es) = .inl e :: receipts es from rfl]
      simp only [Installed.replay,Independent.run,settle,ih]
    | poll a r =>
      have split : receipts (.poll a r :: es) =
          ((release a r).map Sum.inr).toList ++ receipts es := by
        cases eq : release a r <;> simp [receipts,reports,encode,signal,eq]
      rw [split,Independent.run_append,Installed.replay,Kernel.Sites.owner_poll]
      simp only [ih]

def Same (es fs : List Event) := calls es = calls fs ∧ receipts es = receipts fs

theorem replay (same : Same es fs) (g : Branch.Code) (slots : Slots) (i : Nat)
    (loans : Lifetime.Loans) (h : Host) :
    Installed.drive (table g) slots i es = Installed.drive (table g) slots i fs ∧
    Installed.replay loans h es = Installed.replay loans h fs := by
  rw [control,control,owner,owner,same.1,same.2]
  exact ⟨rfl,rfl⟩

/-- Check two independent scripts. Even a failed run has no alternative
    total order that can make it succeed with these same records. -/
theorem exact (ok : check s g entries = true) (schema : Installed.fits slots s.owned) :
    Recursive.Executes s entries loans es h ↔
      (∃ j, Independent.run (poll g slots) 0 (calls es) = some j) ∧
      Independent.run (settle loans) (Execution.initial s) (receipts es) = some h := by
  rw [Recursive.exact_iff ok schema,owner]
  simp only [control]

def units : Independent.Service Call Lifetime.Event := ⟨fun _ => 1,fun _ => 1⟩

def span (es : List Event) :=
  let t := Independent.finish signal units (es.map encode) (0,0)
  max t.1 t.2

theorem service (es : List Event) (limit : Nat) :
    (∀ fs t, Merge signal (calls es) (receipts es) fs →
      Independent.Within signal units (0,0) fs t → max t.1 t.2 ≤ limit) ↔ span es ≤ limit :=
  Independent.deadline (Independent.projections signal (es.map encode)) units (0,0) limit

def Verified (s : Spec) (g : Branch.Code) (entries : Entries) (slots : Slots)
    (loans : Lifetime.Loans) (es : List Event) (j : Nat) (h : Host) :=
  ∀ fs, Same es fs →
    Execution.Result s g entries slots loans fs j h ∧
    Recursive.Executes s entries loans fs h ∧
    Installed.dispatch (table g) 0 (fs.flatMap Event.replies) =
      some (j,(fs.flatMap Event.replies).length) ∧ span fs = span es ∧
    ∀ script, Live.polls script = Execution.polls fs →
      ∃ last, Live.drive (g,0) script = some (Execution.offers fs,last)

theorem every_order (ok : check s g entries = true) (schema : Installed.fits slots s.owned)
    (worker : Installed.drive (table g) slots 0 es = some j)
    (host : Installed.replay loans (Execution.initial s) es = some h) :
    Verified s g entries slots loans es j h := by
  intro fs same
  obtain ⟨ctl,own⟩ := replay same g slots 0 loans (Execution.initial s)
  rw [ctl] at worker
  rw [own] at host
  have exec := (Recursive.exact_iff ok schema).mpr ⟨⟨j,worker⟩,host⟩
  refine ⟨Execution.soundness ok schema worker host,exec,Installed.erase_guards worker,?_,
    fun script eq => ((Recursive.live_iff ok schema script eq).mp exec).2.1⟩
  have l : Merge signal (calls es) (receipts es) (fs.map encode) := by
    rw [same.1,same.2]; exact Independent.projections ..
  unfold span
  rw [Independent.finish_unique l (Independent.projections signal (es.map encode))]

end Koto.Role.Sites
