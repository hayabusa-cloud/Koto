import Proof.EndpointDriver
import Proof.RoleExecution

/-! Connect calls to the exported functions with the host event interface.
    The driver only sees its address and the poll. A separate owner checks
    the original event stream, including completions after logical return. -/
namespace Koto.EndpointHost
open EndpointABI EndpointDriver EndpointRender EndpointTarget
open BranchExecution (Event)
open Installed (Ready Slots view replay)

def next (d : Driver) (slots : Slots) (pc : Nat) : Event → Option Nat
  | .host _ => some pc
  | .poll a q => do
    let (tag,_) ← d pc .offer
    guard (tag ≠ invalid)
    guard (Installed.named slots a && tag == actionTag a)
    let (dst,_) ← d pc (.next (q.observation.control == .ok).toNat q.value.toNat)
    return dst

def drive (d : Driver) (slots : Slots) : Nat → List Event → Option Nat
  | pc, [] => some pc
  | pc, e :: es => (next d slots pc e).bind fun dst => drive d slots dst es

def execute (ext : String) (n : Nat) (bytes : ByteArray)
    (slots : Slots) (pc : Nat) (es : List Event) : Option Nat :=
  (install ext n bytes).bind fun d => drive d slots pc es

theorem step {rs : List Row} (fit : fits rs = true) (h : Implements s rs d)
    (slots : Slots) (pc : Nat) (e : Event) :
    next d slots pc e = Installed.next rs slots pc e := by
  cases e with
  | host => rfl
  | poll a q =>
    cases hit : rs[pc]? with
    | none =>
      rw [next,h.miss hit,Installed.next,hit]
      rfl
    | some r =>
      rw [next,h,h,Installed.next]
      have bound := (table_bounds fit).2.2 _ (List.mem_of_getElem? hit)
      have valid : r.offer ≠ invalid := by unfold invalid; omega
      cases q with
      | mk obs bit =>
        cases bit <;> cases obs.control == .ok <;>
          simp [spec,hit,answer,valid,guard]

variable {code : Branch.Code} {ext : String} {bytes : ByteArray}

theorem run_eq (made : render ext code = .ok bytes) (slots : Slots) (pc : Nat) (es : List Event) :
    execute ext code.length bytes slots pc es = Installed.drive (table code) slots pc es := by
  obtain ⟨d,load,h⟩ := installed made
  have fit := (EndpointMemory.recover_render made).1
  rw [execute,load,Option.bind_some]
  induction es generalizing pc with
  | nil => rfl
  | cons e es ih => rw [drive,Installed.drive,step fit h]; simp only [ih]

/-- The same local checks decide every future suffix. Either the driver
    or the I/O owner may refuse it, and both must admit it to proceed. -/
theorem admission (made : render ext code = .ok bytes) (ready : Ready slots code pc state out)
    (loans : Lifetime.Loans) (es : List Event) :
    ((execute ext code.length bytes slots pc es).isSome ∧
      (replay loans (view state) es).isSome) ↔ (BranchExecution.execute loans state es).isSome := by
  rw [run_eq made]
  exact Installed.exact_run ready

/-- Across two independently rendered graphs, the new address must
    represent the same residual. Physical evidence stays at the owner. -/
theorem replace {other : Branch.Code}
    (old : render ext code = .ok bytes) (fresh : render lang other = .ok target)
    (ready : Ready slots code pc state out) (same : Branch.Represents other dst state.source.program)
    (owner : replay loans (view state) es = some h) :
    (execute ext code.length bytes slots pc es).isSome =
      (execute lang other.length target slots dst es).isSome := by
  rw [run_eq old,run_eq fresh]
  exact Installed.replace ready same owner

theorem source (made : render ext code = .ok bytes)
    (accepted : Surface.check p names s = some out)
    (specialized : Surface.specialize p [] = some b) (image : Branch.matchCode code 0 b = true)
    (schema : Installed.fits slots s.owned)
    (ran : execute ext code.length bytes slots 0 es = some pc)
    (owner : replay loans ⟨s.owned,{}⟩ es = some h) :
    ∃ q env t, Surface.Run ⟨p,[],s⟩ (es.flatMap Event.replies) ⟨q,env,t.source.state⟩ ∧
      Surface.Specializes q env t.source.program ∧ Ready slots code pc t out ∧
      view t = h ∧ Lifetime.Safe loans h.ledger ∧ Lifetime.WellFormed h.ledger ∧
      BranchExecution.Owned loans t ∧ Lifetime.Run loans {} (es.flatMap Event.lifetimes) h.ledger := by
  rw [run_eq made] at ran
  exact Installed.source accepted specialized image schema ran owner

theorem recurring (made : render ext code = .ok bytes) (checked : Role.check s code entries = true)
    (schema : Installed.fits slots s.owned)
    (ran : execute ext code.length bytes slots 0 es = some pc)
    (owner : replay loans (Role.Execution.initial s) es = some h) :
    Role.Execution.Result s code entries slots loans es pc h := by
  rw [run_eq made] at ran
  exact Role.Execution.soundness checked schema ran owner

end Koto.EndpointHost
