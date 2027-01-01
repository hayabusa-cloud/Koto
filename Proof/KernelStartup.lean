import Proof.Argument
import Proof.KernelEntry

/-! Start an open computation with a possibly unfinished argument. The
    provider keeps each requested view. Its used prefix, disjoint from
    the endpoint's resources, must follow the worker through replacement. -/
namespace Koto.Argument
open StagedExecution (Contract Supplies Evaluates)
open Kernel (Interface Program Gate Clock Node Label Port Safe Frontier Custody Codec)
open Installed (Slots Host)

variable {V W : Type} {I : Interface V} {P : Program V} {g : Gate V W}
  {slots : Slots} {loans : Lifetime.Loans} {ambient : W → Prop} {c : Contract}
  {readout : RunnerBoundary.Term → V} {time : Clock W} {Z : Port V}

/-- The provider reserves fresh slots starting at base. Only the used
    prefix is live. A resumption ticket is a different kind of identity. -/
def claims (base used : Nat) := List.range' base used

theorem keep (ok : Valid t cap s) (ran : run cap s k = some u) (base : Nat) :
    ∃ added, claims base u.used = claims base s.used ++ added ∧
      (claims base s.used ++ added).Nodup ∧
      ∀ i ∈ added, base + s.used ≤ i ∧ i < base + cap := by
  obtain ⟨valid,le,_⟩ := prefix_sound ok ran
  obtain ⟨n,eq⟩ := Nat.exists_eq_add_of_le le
  refine ⟨claims (base+s.used) n,by rw [eq]; exact List.range'_append_1.symm,?_,?_⟩
  · unfold claims
    rw [List.range'_append_1]
    exact List.nodup_range'
  · intro i hi
    obtain ⟨j,bound,rfl⟩ := List.mem_range'.mp hi
    have room := valid.room
    simp only [Nat.one_mul]
    omega

/-- One externally visible schedule. The first part counts preparation
    transitions. A short prefix can be inspected with 'residual'. The
    second part starts only at a finished argument. -/
def execute (P : Program V) (g : Gate V W) (loans : Lifetime.Loans)
    (p : Kernel.Term V) (readout : RunnerBoundary.Term → V) (time : Clock W)
    (cap : Nat) (e : RunnerBoundary.Term) (k : Nat) (ls : List (Label V W)) :
    Option (Nat × Node V W) := do
  let s ← run cap ⟨e,0⟩ k
  let .finish := tick cap s | none
  let m ← Kernel.execute P g loans (Kernel.enter p readout (project s.term) time) ls
  return (s.used,m)

/-- Both success and refusal agree with a projection followed by the
    original kernel. The same argument works even for divergent inputs. -/
theorem execute_iff (ty : RunnerBoundary.Typed e t) :
    execute P g loans p readout time cap e k ls = some (used,m) ↔
    used = width t ∧ used ≤ cap ∧
    ∃ n v, Steps (project e) n v ∧ RunnerBoundary.Value v ∧ k = n + used ∧
      Kernel.execute P g loans (Kernel.enter p readout v time) ls = some m := by
  unfold execute
  simp only [bind,Option.bind_eq_some_iff]
  constructor
  · rintro ⟨s,ran,h⟩
    cases done : tick cap s <;> rw [done] at h <;> try contradiction
    simp only [Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at h
    obtain ⟨_,exec,rfl,rfl⟩ := h
    obtain ⟨ok,_,n,steps,cost⟩ := prefix_sound (start ty) ran
    have h := progress ok
    rw [done] at h
    cases h with
    | done val used => exact ⟨used,ok.room,n,_,steps,val,cost.symm,exec⟩
  · rintro ⟨rfl,room,n,v,steps,val,rfl,exec⟩
    obtain ⟨s,ran,done,rfl⟩ := (exact_cost ty).mpr ⟨room,val,n,steps,rfl⟩
    have h := progress (prefix_sound (start ty) ran).1
    rw [done] at h
    cases h with
    | done _ used => exact ⟨s,ran,by simp [done,exec,used]⟩

theorem soundness (checked : Kernel.Checked I P) (gate : g.Valid I ambient)
    (sup : Supplies c e) (world : ambient time.world) (fits : Installed.fits slots c.input.owned)
    (body : Kernel.Typed I [Kernel.Argument (contract c) readout] Z.effects
      c.input p Z.result Z.finish)
    (ran : execute P g loans p readout time cap e k ls = some (used,m)) :
    used = width c.argument ∧ used ≤ cap ∧
    Safe I ambient slots loans c.input.owned Z m ∧ Frontier P g loans Z m ∧
    Custody c loans m.host ∧
    Installed.replay loans ⟨c.input.owned,{}⟩ (ls.flatMap Label.events) = some m.host ∧
    m.time.generation = time.generation + (ls.map Label.spent).sum ∧
    m.time.credit + (ls.map Label.spent).sum = time.credit := by
  obtain ⟨paid,room,_,_,steps,val,_,exec⟩ := (execute_iff sup.1.2.exact.1).mp ran
  exact ⟨paid,room,Kernel.executable_soundness (Z := Z) (c := contract c) checked gate (supply sup)
    (steps.evaluates val) world fits body exec⟩

/-- The installed layout and the original computation agree on the
    retained range as well as the result code and the owner's ledger. -/
theorem installed {Op : Type} {Answer : Op → Type} {X : Type}
    {plan : StagedExecution.Body Op Answer X} {κ : Codec V}
    (checked : Kernel.Checked I P) (gate : g.Valid I ambient) (agree : κ.agrees P)
    (sup : Supplies c e) (world : ambient time.world) (fits : Installed.fits slots c.input.owned)
    (body : Kernel.Typed I [Kernel.Argument (contract c) readout] d
      c.input p (κ.port d c.output).result c.output.state)
    (pre : execute P g loans p readout time cap e k before =
      some (used,⟨.active (Kernel.expand κ b),t,h⟩))
    (image : Branch.matchCode graph pc b = true)
    (runtime : StagedExecution.Run plan slots loans (.running graph pc h) events
      (.running fresh dst j)) :
    ∃ rest ls, execute P g loans p readout time cap e k (before ++ ls) =
        some (used,⟨.active (Kernel.expand κ rest.source.program),t,j⟩) ∧
      used = width c.argument ∧ ls.flatMap Label.events = events ∧ Custody c loans j ∧
      StagedExecution.Live slots loans c fresh dst j rest ∧
      ∃ original, Installed.dispatch (EndpointTarget.table graph) pc
        (events.flatMap BranchExecution.Event.replies) =
        some (original,(events.flatMap BranchExecution.Event.replies).length) ∧
        Branch.Represents graph original rest.source.program := by
  have ty := sup.1.2.exact.1
  obtain ⟨paid,room,n,v,steps,val,cost,exec⟩ := (execute_iff ty).mp pre
  obtain ⟨rest,ls,run,io,held,live,reads⟩ := Kernel.installed_execution
    (d := d) checked gate agree (supply sup) (steps.evaluates val) world fits body exec image runtime
  exact ⟨rest,ls,(execute_iff ty).mpr ⟨paid,room,n,v,steps,val,cost,run⟩,
    paid,io,held,live,reads⟩

end Koto.Argument
