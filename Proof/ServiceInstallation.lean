import Proof.ServiceChange
import Proof.PhysicalOwner
import Proof.KernelInstallation

/-! Replacing the private state of a recurring service while its I/O owner
    continues to dispatch. The public cursor includes the entire reply debt. -/
namespace Koto.Role.ServiceChange.Live
open PhysicalOwner (Call Stock Input Inventory)
open Lifetime (Loans)
open EndpointTarget (actionTag)

structure Version where
  Cell : Type
  states : List Cell
  read : Cell → Cursor
  code : Branch.Code

def Version.image (v : Version) : Image := ⟨v.code,v.states.map v.read⟩

structure Grant where
  member : Nat
  epoch : Nat
  deriving DecidableEq

structure Seat where
  version : Version
  pc : Nat
  members : List Nat
  grant : Grant
  attempts : Nat
  answer : Option Call

def Ready (c : Contract) (initial : Bits) (a : Seat) (x : Cursor) :=
  Certified c initial a.version.image ∧ a.version.image.labels[a.pc]? = some x ∧
    a.grant.member ∈ a.members

/-- The successor owns the next attempt and the complete answer to the last
    attempt. A metadata return can need the original owner even after the
    final kernel write. -/
def move (a : Seat) (s : Stock) (v : Version) (members : List Nat)
    (worker : Nat) (reachable : Bool) : Option Seat :=
  if worker ∈ members ∧ (reachable = true ∨ s.kept = []) then
    (table a.version.image v.image)[a.pc]?.join.map fun pc =>
      {a with version := v, pc, members, grant := ⟨worker,a.grant.epoch+1⟩}
  else none

section
variable {a b d : Seat} {s t u : Stock} {c : Contract} {initial : Bits}
  {v : Version} {members : List Nat} {w : Nat} {route : Bool} {x : Cursor}

theorem possible (ready : Ready c initial a x) :
    (move a s v members w route).isSome ↔
      w ∈ members ∧ (route = true ∨ s.kept = []) ∧ ∃ cell ∈ v.states, v.read cell = x := by
  have find := domain (b := v.image) ready.2.1
  rw [show (∃ j : Nat, v.image.labels[j]? = some x) ↔ ∃ cell ∈ v.states, v.read cell = x by
    rw [← List.mem_iff_getElem?,show v.image.labels = v.states.map v.read from rfl,List.mem_map]] at find
  by_cases allowed : w ∈ members ∧ (route = true ∨ s.kept = [])
  · rw [move,ite_eq_left allowed,Option.isSome_map,find]
    exact ⟨fun h => ⟨allowed.1,allowed.2,h⟩,fun h => h.2.2⟩
  · simp [move,allowed,← and_assoc]

theorem convert (ready : Ready c initial a x) (ok : Certified c initial v.image)
    (moved : move a s v members w route = some b) :
    Ready c initial b x ∧ b.grant.epoch = a.grant.epoch + 1 ∧
      b.attempts = a.attempts ∧ b.answer = a.answer ∧ (route = true ∨ s.kept = []) := by
  unfold move at moved
  split at moved <;> try contradiction
  rename_i valid
  obtain ⟨member,live⟩ := valid
  obtain ⟨j,hit,rfl⟩ := Option.map_eq_some_iff.mp moved
  have address : (table a.version.image v.image)[a.pc]? = some (some j) := by
    cases h : (table a.version.image v.image)[a.pc]? <;> simp_all
  exact ⟨⟨ok,preserved ready.2.1 address,member⟩,rfl,rfl,rfl,live⟩

/-- Reuse the certified transition for every possible input. Implementations
    may disagree on future choices allowed by the contract. -/
theorem all_inputs (ready : Ready c initial a x) (ok : Certified c initial v.image)
    (moved : move a s v members w route = some b) (q : Poll) :
    ∃ j, target b.version.code q b.pc = some (x.offer,j) ∧
      (q.commit = false → j = b.pc) ∧ ∃ y, b.version.image.labels[j]? = some y ∧
      ∀ e : Event, e.poll = q → e.offer = x.offer → Permitted c x e y :=
  let dst := (convert ready ok moved).1
  progress dst.1 dst.2.1 q

def event (p : Call) : Event :=
  ⟨actionTag p.1,p.2.1.observation,p.2.1.value⟩

def request (a : Seat) (g : Grant) (n : Nat) : Bool :=
  g == a.grant && n == a.attempts + 1

def recover (a : Seat) (g : Grant) (n : Nat) : Option Call :=
  if g = a.grant ∧ n = a.attempts then a.answer else none

def advance (a : Seat) (pc : Nat) (p : Call) : Seat :=
  {a with pc, attempts := a.attempts + 1, answer := some p}

theorem retry (ready : Ready c initial (advance a i p) x) (ok : Certified c initial v.image)
    (moved : move (advance a i p) s v members w route = some b) :
    recover b b.grant (a.attempts+1) = some p ∧ request b b.grant (a.attempts+1) = false ∧
    ∀ n, request b a.grant n = false := by
  obtain ⟨_,age,n,last,_⟩ := convert ready ok moved
  simp only [advance] at age n last
  have ne : a.grant ≠ b.grant := fun eq => by rw [eq] at age; omega
  simp [recover,request,n,last,ne]

/-- This is the installed numeric poll, including the actual progress and
    outcome. The session adapter has to consume every multishot tail first. -/
def execute (a : Seat) (slots : Installed.Slots) (p : Call) : Option Nat :=
  if p.2.1.observation.control = .errMore then none else
    PhysicalOwner.invoke a.version.code slots a.pc p

theorem one (step : execute a slots p = some j) :
    (event p).observed.control ≠ .errMore ∧
    target a.version.code (event p).poll a.pc = some ((event p).offer,j) := by
  unfold execute at step
  split at step
  · contradiction
  next one =>
    refine ⟨one,?_⟩
    simp only [PhysicalOwner.invoke,Installed.next,bind,Option.bind_eq_some_iff] at step
    obtain ⟨row,atPC,h⟩ := step
    simp [guard] at h
    simp [target,atPC,event,Event.poll,h]

end

inductive Path (c : Contract) (initial : Bits) (loans : Loans) (slots : Installed.Slots) :
    Seat → Stock → List Input → Seat → Stock → Prop where
  | stop : Path c initial loans slots a s [] a s
  | poll (current : request a g n = true)
      (machine : execute a slots p = some j)
      (effect : PhysicalOwner.Step loans s [.inl p] t)
      (rest : Path c initial loans slots (advance a j p) t es b u) :
      Path c initial loans slots a s (.inl p :: es) b u
  | owner (effect : PhysicalOwner.Step loans s xs t) (silent : Independent.actions xs = [])
      (rest : Path c initial loans slots a t es b u) :
      Path c initial loans slots a s (xs ++ es) b u
  | replace (ok : Certified c initial v.image)
      (done : move a s v members w route = some d)
      (rest : Path c initial loans slots d s es b u) :
      Path c initial loans slots a s es b u

variable {loans : Loans} {slots : Installed.Slots} {es : List Input}
variable {a b : Seat} {s t : Stock} {c : Contract} {initial : Bits} {x : Cursor}

theorem fenced (path : Path c initial loans slots a s es b t)
    (old : g.epoch < a.grant.epoch) (n : Nat) : request b g n = false := by
  have mono : a.grant.epoch ≤ b.grant.epoch := by
    clear old
    induction path with
    | stop => exact Nat.le_refl _
    | poll _ _ _ _ ih | owner _ _ _ ih => exact ih
    | replace _ moved _ ih =>
      unfold move at moved
      split at moved <;> try contradiction
      obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp moved
      exact Nat.le_trans (Nat.le_succ _) ih
  have ne : g ≠ b.grant := fun eq => by rw [eq] at old; omega
  simp [request,ne]

/-- Completion delivery and any number of installations can intervene
    between losing a reply and looking it up. Until the next attempt the
    new grant can recover the old reply and spend exactly the next number. -/
theorem uninterrupted (path : Path c initial loans slots a s es b t)
    (ready : Ready c initial a x) (quiet : Independent.actions es = []) :
    Ready c initial b x ∧ recover b b.grant a.attempts = a.answer ∧
      ∀ n, request b b.grant n = true ↔ n = a.attempts + 1 := by
  induction path with
  | stop => simp [ready,recover,request]
  | poll => simp [Independent.actions] at quiet
  | owner _ silent _ ih =>
    simp only [Independent.actions] at silent quiet
    rw [List.filterMap_append,silent,List.nil_append] at quiet
    exact ih ready quiet
  | replace ok moved _ ih =>
    obtain ⟨next,_,attempts,answer,_⟩ := convert ready ok moved
    simpa only [attempts,answer] using ih next quiet

-- The host in the service history records the exact polls in reverse
-- order. The provider proof reconstructs all interleaved physical steps.
def log (past : List Call) (e : Event) (after : List Call) :=
  ∃ p, e = event p ∧ after = p :: past

theorem history (path : Path c initial loans slots a s es b t) (ready : Ready c initial a x)
    (past : List Call) :
    PhysicalOwner.Prefix loans s es t ∧
    ∃ y, Ready c initial b y ∧ History log c x past ((Independent.actions es).map event) y
      ((Independent.actions es).reverse ++ past) := by
  induction path generalizing x past with
  | stop => exact ⟨.nil,x,ready,.stop⟩
  | replace ok moved _ ih => exact ih (convert ready ok moved).1 past
  | @owner _ _ xs _ _ _ _ effect silent _ ih =>
    obtain ⟨physical,y,good,h⟩ := ih ready past
    refine ⟨.cons effect physical,y,good,?_⟩
    simp only [Independent.actions] at silent ⊢
    simpa only [Independent.actions,List.filterMap_append,silent,List.nil_append] using h
  | @poll a _ _ p j s t _ _ _ _ machine effect _ ih =>
    have sent := (one machine).2
    obtain ⟨_,next,_,y,pc,permitted⟩ := progress ready.1 ready.2.1 (event p).poll
    rw [show a.version.image.code = a.version.code from rfl,sent] at next
    obtain ⟨offer,rfl⟩ := Prod.mk.inj (Option.some.inj next)
    obtain ⟨physical,z,good,h⟩ := ih ⟨ready.1,pc,ready.2.2⟩ (p :: past)
    refine ⟨.cons effect physical,z,good,?_⟩
    simp only [Independent.actions,List.filterMap_cons,Sum.getLeft?,List.map_cons,
      List.reverse_cons,List.append_assoc,List.singleton_append]
    exact .poll (permitted _ rfl offer) ⟨p,rfl,rfl⟩ h

theorem sound (path : Path c initial loans slots a s es b t) (ready : Ready c initial a x)
    (valid : Inventory rs s) :
    (∃ y, Ready c initial b y ∧ History log c x [] ((Independent.actions es).map event) y
      (Independent.actions es).reverse) ∧
    Installed.replay loans s.host (es.flatMap PhysicalOwner.expand) = some t.host ∧
    Inventory rs t ∧ (PhysicalOwner.admissions es).Nodup ∧
    ∀ r ∈ t.held, (Kernel.Sites.settle loans t.host (.inr r)).isSome ↔
      ¬Kernel.Sites.Uses t.pending (fun z => loans z.key) r := by
  obtain ⟨physical,y,dst,h⟩ := history path ready []
  obtain ⟨inv,replayed,_⟩ := physical.cut valid
  exact ⟨⟨y,dst,by simpa using h⟩,replayed,inv,(PhysicalOwner.once physical valid).1,
    PhysicalOwner.clearance inv loans⟩

end Koto.Role.ServiceChange.Live

namespace Koto.Kernel.Live
open Installed (Slots)
open Independent (run)
open Sites (Worker)
open Role.Sites (calls)
open PhysicalOwner (Inventory Stock Prefix)
open LiveRevision (Plan)
open EndpointTarget (table)

variable {V U Y W : Type} {I : Interface V} {P : Program V} {g : Gate V W}
  {ambient : W → Prop} {slots : Slots} {loans : Lifetime.Loans}
  {initial : List Sequence.Resource} {L : Layout V U} {tables : Nat → Program V}
  {κ : Codec V} {d : Row} {out : Sequence.Result} {t : Clock W}
  {s : Layout.Schedule V W U Y} {start : LiveRevision.Cursor}
  {a b : Stock} {z : Worker U W} {y : Worker Y W}

/-- A change of layout and a change of method can share a physical cut.
    The resulting ledger comes from the producer, including completions
    received while the old worker was suspended. -/
theorem physical_handoff (base : Guarded word I P) (gate : g.Valid I ambient) (agree : κ.agrees P)
    (ok : Paired I P ambient slots loans initial κ d out t L z a.host start)
    (updates : ∀ i < (s.commands L).length, Joint.Update I P (tables i))
    (valid : Inventory initial a) (owner : Prefix loans a es b)
    (plan : Plan start.code (es.flatMap PhysicalOwner.expand))
    (same : polls (s.commands L) = calls (es.flatMap PhysicalOwner.expand))
    (played : s.playWith g L tables z = some y) :
    Inventory initial b ∧ (PhysicalOwner.admissions es).Nodup ∧
    ∃ dst, plan.play slots start.pc = some dst ∧
      Paired I P ambient slots loans initial κ d out t (s.last L) y b.host dst ∧
      plan.erase.run (table start.code).toArray start.pc =
        some ((table dst.code).toArray,dst.pc,((es.flatMap PhysicalOwner.expand).flatMap BranchExecution.Event.replies).length) := by
  obtain ⟨inv,history,_⟩ := owner.cut valid
  rw [Role.Sites.owner] at history
  exact ⟨inv,(PhysicalOwner.once owner valid).1,handoff base gate agree ok updates plan same played history⟩

end Koto.Kernel.Live
