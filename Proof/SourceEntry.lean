import Proof.SourceArgument
import Proof.SourceControl
import Proof.SourceStep

/-! A single derivation for an owned argument, the guard inspection,
    and the computation in its enclosing context. Closing inputs and
    primitive contracts suffice, including for a nonreturning body. -/
namespace Koto.SourceEntry
open Kernel
open Sequence (Resource Kind Session)
open LexicalOwnership (Schema shape names)
open OwnershipPlan (compile origins row Assignment)
open OwnedContext (Residual Surround exitPort)
open Installed (Slots)
variable {C A V W : Type}

inductive Wrapper (V : Type) where
  | bind (q : Body V)
  | handle (h : Nat)

def Wrapper.lower : Wrapper V → Frame V
  | .bind q => .bind q.lower
  | .handle h => .handler h

def surround : List (Wrapper V) → Body V → Body V
  | [], p => p
  | .bind q :: ks, p => .bind (surround ks p) q
  | .handle h :: ks, p => .handle h (surround ks p)

theorem surround_lower (ks : List (Wrapper V)) (p : Body V) :
    (surround ks p).lower = plug (ks.map Wrapper.lower) p.lower := by
  induction ks with
  | nil => rfl
  | cons w ks ih => cases w <;> simp [surround,Wrapper.lower,Body.lower,plug,ih]

/-- Invert source typing to obtain both open premises, including the
    input session of each saved frame. No stack certificate is an input. -/
theorem decompose {I : Interface V} {Z : Port V}
    (typed : Derive I Γ s (surround ks p) Z) :
    ∃ X, Derive I Γ s p X ∧ Surround I Γ X (ks.map Wrapper.lower) Z := by
  induction ks generalizing Z with
  | nil => exact ⟨Z,typed,.nil⟩
  | cons w ks ih =>
    cases w with
    | bind q =>
      cases typed with
      | bind first tail =>
        obtain ⟨_,inner,frames⟩ := ih first
        exact ⟨_,inner,.bind (.weaken frames fun _ _ => Or.inl)
          (tail.lower.weaken fun _ _ => Or.inr)⟩
    | handle h =>
      cases typed with
      | handle first ext sort finish =>
        obtain ⟨_,inner,frames⟩ := ih first
        have inside := frames.weaken ext
        rw [sort,finish] at inside
        exact ⟨_,inner,.handle inside (.refl _)⟩

structure Source (C A V : Type) (k : Kind) where
  argument : LexicalOwnership.Term (.resource k)
  policy : C → A
  inspect : GuardRead.Body C A Resource
  encode : List A → V
  body : Body V
  frames : List (Wrapper V)

def Source.sort (e : Source C A V k) : SortOf V := fun v => ∃ obs, e.encode obs = v

/-- The declaration checks source names, binds one observation variable
    and checks all surrounding code in the same open derivation. -/
inductive Judgment (I : Interface V) (Γ : Context V) (s : Schema) (session : Option Session)
    (e : Source C A V k) : Schema → Port V → Prop where
  | letOwner : Use s e.argument t → Reads e.inspect →
      Derive I (e.sort :: Γ) ⟨[],session⟩ (surround e.frames e.body) Z →
      Z.finish.owned = [] → Judgment I Γ s session e t Z

def Source.close (e : Source C A V k) (ρ : Nat → Atom V) (obs : List A) : Nat → Atom V
  | 0 => .lit (e.encode obs)
  | i+1 => ρ i

structure Inputs (V W : Type) where
  owners : Assignment
  frame : LexicalOwnership.Row
  values : Nat → Atom V
  clock : Clock W

def Inputs.row (u : Inputs V W) (s : Schema) := OwnershipPlan.row u.owners (origins s)

structure Supplies (Γ : Context V) (s : Schema) (slots : Slots) (u : Inputs V W) : Prop where
  ordinary : Assign Γ [] u.values
  fresh : (names (u.row s ++ u.frame)).Nodup
  unique : ((u.row s ++ u.frame).map Prod.snd).Nodup
  fits : Installed.fits slots ((u.row s ++ u.frame).map Prod.snd)

structure Start (A V W : Type) where
  observations : List A
  owner : Resource
  caller : LexicalOwnership.Row
  node : Node V W

def make (e : Source C A V k) (u : Inputs V W) (xs : List A) (r : Resource)
    (rest : LexicalOwnership.Row) : Start A V W :=
  let p := (surround e.frames e.body).lower.sub (e.close u.values xs)
  ⟨xs,r,rest ++ u.frame,
    ⟨.active (.bind p (.action (.release r))),u.clock,⟨r :: (rest ++ u.frame).map Prod.snd,{}⟩⟩⟩

/-- The source let uses ordinary execution of pattern matching. The
    projected test can branch on a report before the final transfer. -/
inductive Enter (s : Schema) (e : Source C A V k) (u : Inputs V W) : Start A V W → Prop where
  | intro : LexicalOwnership.Eval .uncheckedExit (u.row s) e.argument (.token n) rest [] →
      Observe ⟨e.policy,⟨k,n⟩⟩ e.inspect xs v → Enter s e u (make e u xs v.focus rest)

variable {I : Interface V} {Γ : Context V} {Z : Port V} {e : Source C A V k}
  {u : Inputs V W} {slots : Slots} {loans : Lifetime.Loans} {ambient : W → Prop}
  {D : Definitions V} {g : Gate V W}

theorem close_typed (ordinary : Assign Γ [] u.values) (xs : List A) :
    Assign (e.sort :: Γ) [] (e.close u.values xs) := by
  intro i B eq
  cases i with
  | zero =>
    cases Option.some.inj eq
    exact .lit ⟨xs,rfl⟩
  | succ i => exact ordinary i B eq

/-- The same named caller row survives every nonterminal prefix. -/
def Live (I : Interface V) (ambient : W → Prop) (slots : Slots) (loans : Lifetime.Loans)
    (Z : Port V) (start : Start A V W) (m : Node V W) :=
  Residual I ambient slots loans Z start.owner (start.caller.map Prod.snd) m

theorem begin_unique (read : Reads e.inspect)
    (plan : compile e.argument s = some ⟨.token x,out,[]⟩) (u : Inputs V W) :
    let r : Resource := ⟨k,u.owners k x⟩
    let owner : GuardRead.Guard C A Resource := ⟨e.policy,r⟩
    ∀ a, Enter s e u a ↔ a = make e u (e.inspect.run owner).1 r (row u.owners out) := by
  intro r owner a
  have project := (OwnedContext.project (reads_iff.mp read) owner owner).2
  rw [GuardRead.observations] at project
  constructor
  · intro h
    cases h with
    | intro raw obs =>
      obtain ⟨rfl,rfl,_⟩ := (source_iff plan u.owners).mp raw
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (((read.exact owner).mp obs).trans project)
      rfl
  · rintro rfl
    have obs := (read.exact owner).mpr project.symm
    exact .intro ((source_iff plan u.owners).mpr ⟨rfl,rfl,rfl⟩) obs

def goal (I : Interface V) (Z : Port V) (a : Start A V W) :=
  exitPort I Z a.owner (a.caller.map Prod.snd)

/-- A caller can test any schedule, including an empty or refused
    schedule. A reached node is itself a starting point for the law. -/
structure Continues (I : Interface V) (P : Program V) (g : Gate V W)
    (ambient : W → Prop) (slots : Slots) (loans : Lifetime.Loans) (Z : Port V)
    (a : Start A V W) (m : Node V W) : Prop where
  live : Live I ambient slots loans Z a m
  progress : Frontier P g loans (goal I Z a) m
  exact : ∀ ls n, SourceStep.Steps P g loans m ls n ↔ execute P g loans m ls = some n
  refused : ∀ ls, execute P g loans m ls = none ↔ ¬ ∃ n, SourceStep.Steps P g loans m ls n
  after : ∀ ls n, SourceStep.Steps P g loans m ls n →
    Live I ambient slots loans Z a n ∧ Frontier P g loans (goal I Z a) n ∧
    Installed.replay loans m.host (ls.flatMap Label.events) = some n.host

theorem continue_at {a : Start A V W} (defs : WellFormed I D) (gate : g.Valid I ambient)
    (live : Live I ambient slots loans Z a m) :
    Continues I D.lower g ambient slots loans Z a m := by
  obtain ⟨front,exactRun,refuse,_⟩ := SourceStep.correspondence
    (defs.checked.frame _) (g := g) ⟨gate.extend,gate.answer⟩ live.safe
  exact ⟨live,front,exactRun,refuse,fun ls n run =>
    Residual.run live defs.checked gate ((exactRun ls n).mp run)⟩

theorem Continues.more {a : Start A V W} (defs : WellFormed I D) (gate : g.Valid I ambient)
    (ok : Continues I D.lower g ambient slots loans Z a m)
    (run : SourceStep.Steps D.lower g loans m ls n) :
    Continues I D.lower g ambient slots loans Z a n :=
  continue_at defs gate (ok.after ls n run).1

theorem account {a : Start A V W} (ok : Continues I P g ambient slots loans Z a m) :
    ((OwnedContext.Returned m.focus ∧ m.host.held = a.caller.map Prod.snd ∧
      m.host.ledger.retired = [a.owner]) ∨
     (¬OwnedContext.Returned m.focus ∧ m.host.held = a.owner :: a.caller.map Prod.snd ∧
      m.host.ledger.retired = [])) ∧
    ∀ q ∈ m.host.ledger.live, ∀ r ∈ loans q, r ∈ m.host.held :=
  Residual.account ok.live

/-- The only premises about the program are the source derivation and
    the contracts of its named definitions. Neither a compiled argument
    nor a successful schedule is supplied. The caller frame retains
    names as well as identities, in the order in which they arrived. -/
theorem sound (loans : Lifetime.Loans) (typing : Judgment I Γ s session e t Z)
    (defs : WellFormed I D) (inputs : Supplies Γ s slots u)
    (gate : g.Valid I ambient) (world : ambient u.clock.world) :
    ∃ a, (∀ b, Enter s e u b ↔ b = a) ∧
      shape a.caller = t ++ shape u.frame ∧
      (∃ x out, compile e.argument s = some ⟨.token x,out,[]⟩ ∧
        a.owner = ⟨k,u.owners k x⟩ ∧ a.caller = row u.owners out ++ u.frame ∧
        OwnershipPlan.leftover (u.row s) (.token (k := k) a.owner.name) [] ++ u.frame = a.caller) ∧
      Continues I D.lower g ambient slots loans Z a a.node := by
  cases typing with
  | letOwner use read typed neutral =>
    obtain ⟨x,out,plan,shapeOut⟩ := use.plan
    obtain ⟨X,inner,frames⟩ := decompose typed
    let r : Resource := ⟨k,u.owners k x⟩
    let owner : GuardRead.Guard C A Resource := ⟨e.policy,r⟩
    let obs := (e.inspect.run owner).1
    let rest := row u.owners out
    let a := make e u obs r rest
    have nd := inputs.unique
    have fits := inputs.fits
    rw [List.map_append] at nd fits
    have result := OwnedContext.sound (loans := loans) (t := u.clock)
      (session := session) plan u.owners (u.frame.map Prod.snd) nd fits
      e.policy owner (reads_iff.mp read) (ρ := e.close u.values)
      (fun xs => close_typed inputs.ordinary xs) inner.lower frames neutral defs.checked gate world
    obtain ⟨_,left,_,moved,all⟩ := result
    refine ⟨a,begin_unique read plan u,?_,⟨x,out,plan,rfl,rfl,?_⟩,continue_at defs gate ?_⟩
    · change shape (row u.owners out ++ u.frame) = _
      rw [LexicalOwnership.shape_append,← shapeOut]
      simp [shape,row,OwnershipPlan.handle,List.map_map,Function.comp_def]
    · exact congrArg (· ++ u.frame) left
    · have start := (all [] _ rfl).1
      rw [moved] at start
      simp only [Live,a,make,obs,rest,owner,r,surround_lower,List.map_append]
      exact start

end Koto.SourceEntry
