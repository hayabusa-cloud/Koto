import Proof.SourceMachine
import Proof.SourceFraming
import Proof.SourceCoherence

/-! Source-to-execution soundness for a lexical argument, branching
    guard inspection, and an annotated open body with its callers. -/
namespace Koto.SourceEntry
open Kernel
open Sequence (Resource State)
open Installed (Slots)
open LexicalOwnership (Schema names shape)
variable {C A V W : Type} {I : Interface V} {D : Definitions V} {X : Port V}
  {g : Gate V W} {ambient : W → Prop} {slots : Slots} {loans : Lifetime.Loans}
  {a : Start A V W} {e : Source C A V k} {u : Inputs V W} {Γ : Context V} {s : Schema}

def Start.inventory (a : Start A V W) := a.owner :: a.caller.map Prod.snd

/-- Compute both outputs before discharging primitive contracts.
    Independent branches must still pass the body check. -/
def outputs (I : Interface V) (s : Schema) (session : Option Sequence.Session)
    (e : Source C A V k) : Option (Schema × Port V) := do
  let t ← LexicalOwnership.check e.argument s
  let X ← (surround e.frames e.body).summary I ⟨[],session⟩
  guard X.finish.owned.isEmpty
  return (t,X)

def constraints (I : Interface V) (Γ : Context V) (session : Option Sequence.Session)
    (e : Source C A V k) :=
  transfers e.argument = true ∧ GuardRead.Typed .name e.inspect ∧
    (surround e.frames e.body).check I (e.sort :: Γ) ⟨[],session⟩

theorem checks_iff : Judgment I Γ s session e t X ↔
    outputs I s session e = some (t,X) ∧ constraints I Γ session e := by
  constructor
  · intro h
    cases h with
    | letOwner arg read d neutral =>
      obtain ⟨clean,ok⟩ := check_iff.mp arg
      exact ⟨by simp [outputs,ok,d.summary,neutral,guard],clean,reads_iff.mp read,d.check⟩
  · rintro ⟨out,clean,read,checked⟩
    obtain ⟨Z,d⟩ := Body.derive _ checked
    cases ok : LexicalOwnership.check e.argument s <;> simp [outputs,ok,d.summary,guard] at out
    split at out
    · simp only [Option.bind_some,Option.some.injEq,Prod.mk.injEq] at out
      obtain ⟨rfl,rfl⟩ := out
      exact .letOwner (check_iff.mpr ⟨clean,ok⟩) (reads_iff.mpr read) d (by simpa using ‹_›)
    · contradiction

/-- Close variables and bind the release on the source itself. -/
def start (e : Source C A V k) (u : Inputs V W) (a : Start A V W) : Config V W :=
  let p := (surround e.frames e.body).sub (e.close u.values a.observations)
  ⟨.active (.bind p (.action (.release a.owner))),u.clock,⟨a.inventory,{}⟩⟩

theorem start_lower (h : Enter s e u a) : (start e u a).lower = a.node := by
  cases h
  simp only [start,make,Start.inventory,Config.lower,Control.lower,Body.lower,Body.sub_lower]

theorem start_typed (d : Judgment I Γ s session e t X) (supply : Supplies Γ s slots u)
    (world : ambient u.clock.world) (entered : Enter s e u a) :
    (names a.caller).Nodup ∧
    Ready (I.frame a.inventory) ambient slots loans a.inventory (goal I X a) (start e u a) := by
  cases d with
  | letOwner use read body neutral =>
    obtain ⟨x,out,plan,_⟩ := use.plan
    have chosen : LexicalOwnership.Eval .lexical (u.row s) e.argument
        (.token (u.owners k x)) (OwnershipPlan.row u.owners out) [] :=
      (OwnershipPlan.instantiate plan u.owners _).mpr rfl
    have transfer := OwnedContext.split chosen
    have eq := (begin_unique read plan u a).mp entered
    have remain : a.caller.Sublist (u.row s ++ u.frame) := by
      rw [eq]
      exact transfer.2.append_right _
    have perm : a.inventory.Perm ((u.row s ++ u.frame).map Prod.snd) := by
      rw [eq]
      simp only [Start.inventory,make,List.map_append]
      exact transfer.1.append_right _
    have init : Physical slots loans a.inventory ⟨a.inventory,session⟩ ⟨a.inventory,{}⟩ :=
      Physical.start (s := ⟨a.inventory,session⟩) (perm.nodup_iff.mpr supply.unique)
        (fun r h => supply.fits r (perm.mem_iff.mp h))
    have closed := (body.sub (close_typed (e := e) supply.ordinary a.observations)).frame a.inventory
    have release : Sequence.Action.Valid (.release a.owner) (X.finish.frame a.inventory)
        (goal I X a).finish := by
      have valid := Sequence.Action.Valid.release (s := X.finish.session)
        (show a.owner ∈ a.inventory from .head _)
      simpa [State.frame,neutral,goal,OwnedContext.exitPort,Start.inventory] using valid
    have typed := Derive.bind closed (Derive.action release)
    exact ⟨supply.fresh.sublist (remain.map Prod.fst),world,_,init,
      typed.atPort.widen fun _ _ h => Or.elim h id False.elim⟩

/-- Both sides of the correspondence have reusable invariants, indexed
    by the same named complement and the same host. -/
structure Linked (I : Interface V) (D : Definitions V) (g : Gate V W)
    (ambient : W → Prop) (slots : Slots) (loans : Lifetime.Loans)
    (X : Port V) (a : Start A V W) (m : Config V W) : Prop where
  source : Ready (I.frame a.inventory) ambient slots loans a.inventory (goal I X a) m
  target : Continues I D.lower g ambient slots loans X a m.lower
  accepts : ∀ ls y, execute D.lower g loans m.lower ls = some y ↔
    ∃ n, History (I.frame a.inventory) D g loans m ls n ∧ n.lower = y
  rejects : ∀ ls, execute D.lower g loans m.lower ls = none ↔
    ¬ ∃ n, History (I.frame a.inventory) D g loans m ls n

theorem link (wf : WellFormed I D) (gate : g.Valid I ambient)
    (src : Ready (I.frame a.inventory) ambient slots loans a.inventory (goal I X a) m)
    (tgt : Continues I D.lower g ambient slots loans X a m.lower) :
    Linked I D g ambient slots loans X a m := by
  have ok : g.Valid (I.frame a.inventory) ambient := ⟨gate.extend,gate.answer⟩
  have iffRun := fun ls y => machine_iff (ls := ls) (y := y) (wf.frame _) ok src
  refine ⟨src,tgt,iffRun,?_⟩
  intro ls
  constructor
  · rintro reject ⟨n,run⟩
    have h := (iffRun ls n.lower).mpr ⟨n,run,rfl⟩
    rw [reject] at h
    contradiction
  · intro reject
    cases eq : execute D.lower g loans m.lower ls with
    | none => rfl
    | some y =>
      obtain ⟨_,h,_⟩ := (iffRun ls y).mp eq
      exact False.elim (reject ⟨_,h⟩)

theorem Linked.after (wf : WellFormed I D) (gate : g.Valid I ambient)
    (h : Linked I D g ambient slots loans X a m)
    (run : History (I.frame a.inventory) D g loans m ls n) :
    Linked I D g ambient slots loans X a n :=
  link wf gate (run.preserves (wf.frame _) ⟨gate.extend,gate.answer⟩ h.source)
    (h.target.more wf gate (SourceStep.steps_iff.mpr run.lower))

theorem Linked.owner (h : Linked I D g ambient slots loans X a m) :
    ((OwnedContext.Returned m.lower.focus ∧ m.host.held = a.caller.map Prod.snd ∧
      m.host.ledger.retired = [a.owner]) ∨
     (¬OwnedContext.Returned m.lower.focus ∧ m.host.held = a.inventory ∧
      m.host.ledger.retired = [])) ∧
    ∀ q ∈ m.host.ledger.live, ∀ r ∈ loans q, r ∈ m.host.held :=
  account h.target

theorem soundness (loans : Lifetime.Loans) (d : Judgment I Γ s session e t X)
    (wf : WellFormed I D) (inputs : Supplies Γ s slots u)
    (gate : g.Valid I ambient) (world : ambient u.clock.world) :
    ∃ a, (∀ b, Enter s e u b ↔ b = a) ∧
      shape a.caller = t ++ shape u.frame ∧ (names a.caller).Nodup ∧
      (∃ x out, OwnershipPlan.compile e.argument s = some ⟨.token x,out,[]⟩ ∧
        a.owner = ⟨k,u.owners k x⟩ ∧ a.caller = OwnershipPlan.row u.owners out ++ u.frame ∧
        OwnershipPlan.leftover (u.row s) (.token (k := k) a.owner.name) [] ++ u.frame = a.caller) ∧
      (start e u a).lower = a.node ∧ Linked I D g ambient slots loans X a (start e u a) := by
  obtain ⟨a,unique,shape,chosen,ok⟩ := sound loans d wf inputs gate world
  have entered := (unique a).mpr rfl
  have eq := start_lower entered
  obtain ⟨fresh,src⟩ := start_typed (loans := loans) d inputs world entered
  exact ⟨a,unique,shape,fresh,chosen,eq,link wf gate src (by rw [eq]; exact ok)⟩

end Koto.SourceEntry
