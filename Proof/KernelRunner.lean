import Proof.KernelHost

/-! Evaluation and suspension share one host. A completion can arrive
    while the source waits for an answer. The transition relation never
    reads a typing derivation, an output contract or a ghost session. -/
namespace Koto.Kernel
open Sequence (State Resource)
open Installed (Slots Host observe replay)
open BranchExecution (Event)

/-- An ambient transition and a decision about the current request.
    The decision can inspect the proposed world and answer. -/
structure Gate (V W : Type) where
  extendsTo : W → W → Bool
  permits : W → Op → V → V → Bool

structure Gate.Valid (gate : Gate V W) (I : Interface V) (ambient : W → Prop) : Prop where
  extend : ∀ w u, ambient w → gate.extendsTo w u = true → ambient u
  answer : ∀ w o a v, ambient w → I.input o a → gate.permits w o a v = true → I.answer o v

structure Clock (W : Type) where
  world : W
  generation : Nat
  credit : Nat

inductive Focus (V : Type) where
  | active (p : Term V)
  | parked (op : Op) (argument : V) (frames : Stack V)

structure Node (V W : Type) where
  focus : Focus V
  time : Clock W
  host : Host

inductive Label (V W : Type) where
  | silent
  | save
  | resume (token : Nat) (world : W) (answer : V)
  | io (event : Event)

def Label.events : Label V W → List Event
  | .io e => [e]
  | _ => []

def Label.spent : Label V W → Nat
  | .resume .. => 1
  | _ => 0

variable {V W : Type} {I : Interface V} {P : Program V} {g : Gate V W}
  {slots : Slots} {loans : Lifetime.Loans} {ambient : W → Prop}
  {initial : List Resource} {Z : Port V}

/-- Retry preserves the entire term. Only a committed poll supplies
    a value to the saved action context. -/
def deliver (P : Program V) (p : Term V) (a : Sequence.Action)
    (ks : Stack V) (r : Branch.Reply) :=
  if r.observation.control = .ok then plug ks (.ret (.lit (P.reply a r.value))) else p

inductive Move (P : Program V) (g : Gate V W) (loans : Lifetime.Loans) :
    Node V W → Label V W → Node V W → Prop where
  | reduce : Step P p q → Move P g loans ⟨.active p,t,h⟩ .silent ⟨.active q,t,h⟩
  | save : Exposed P p o a ks →
      Move P g loans ⟨.active p,t,h⟩ .save ⟨.parked o a ks,t,h⟩
  | resume : g.extendsTo w u = true → g.permits u o a v = true →
      Move P g loans ⟨.parked o a ks,⟨w,n,k+1⟩,h⟩ (.resume n u v)
        ⟨.active (plug ks (.ret (.lit v))),⟨u,n+1,k⟩,h⟩
  | host : observe loans h (.host e) = some j →
      Move P g loans ⟨f,t,h⟩ (.io (.host e)) ⟨f,t,j⟩
  | poll : Offer p a ks → observe loans h (.poll a r) = some j →
      Move P g loans ⟨.active p,t,h⟩ (.io (.poll a r)) ⟨.active (deliver P p a ks r),t,j⟩

def At (I : Interface V) (Z : Port V) (s : State) : Focus V → Prop
  | .active p => Typed I [] Z.effects s p Z.result Z.finish
  | .parked o a ks => I.input o a ∧ Z.effects o s ∧ Hole I ks (I.answer o) s Z

def Safe (I : Interface V) (ambient : W → Prop) (slots : Slots) (loans : Lifetime.Loans)
    (initial : List Resource) (Z : Port V) (m : Node V W) :=
  ambient m.time.world ∧ ∃ s, Physical slots loans initial s m.host ∧ At I Z s m.focus

theorem Move.preserves_guarded (checked : Guarded word I P) (gate : g.Valid I ambient)
    (ok : Safe I ambient slots loans initial Z m) (move : Move P g loans m l n) :
    Safe I ambient slots loans initial Z n := by
  obtain ⟨world,s,physical,active⟩ := ok
  cases move with
  | reduce step =>
    obtain ⟨u,entry,body⟩ := checked.preservation active step
    refine ⟨world,u,?_,body⟩
    cases entry with
    | same => exact physical
    | turn => exact ⟨physical.wf,physical.schema,physical.held,physical.owned,
        physical.partition,physical.safe,physical.valid⟩
  | save seen => exact ⟨world,s,physical,seen.cut checked active⟩
  | resume ext passed =>
    obtain ⟨arg,_,hole⟩ := active
    have w := gate.extend _ _ world ext
    exact ⟨w,s,physical,hole [] _ (.lit (gate.answer _ _ _ _ w arg passed))⟩
  | host obs => exact ⟨world,s,physical.host obs,active⟩
  | poll offer obs =>
    rename_i r _ _
    rcases r with ⟨⟨progress,ctrl⟩,b⟩
    by_cases eq : ctrl = .ok
    · subst ctrl
      obtain ⟨t,act,_⟩ := offer.cut active
      exact ⟨world,t,physical.commit act obs,
        offer.commit checked active (Sequence.Action.advance_iff.mpr act) b⟩
    · simp [observe,eq] at obs
      subst_vars
      exact ⟨world,s,physical,by simpa [deliver,eq] using active⟩

theorem Move.preserves (checked : Checked I P) (gate : g.Valid I ambient)
    (ok : Safe I ambient slots loans initial Z m) (move : Move P g loans m l n) :
    Safe I ambient slots loans initial Z n :=
  move.preserves_guarded checked.guarded gate ok

theorem resume_iff :
    (∃ next, Move P g loans ⟨.parked o a ks,t,h⟩ (.resume n u v) next) ↔
    n = t.generation ∧ 0 < t.credit ∧ g.extendsTo t.world u = true ∧ g.permits u o a v = true := by
  constructor
  · rintro ⟨_,move⟩
    cases move with
    | resume ext passed => exact ⟨rfl,Nat.succ_pos _,ext,passed⟩
  · rcases t with ⟨w,j,_|k⟩
    · simp
    · rintro ⟨rfl,_,ext,passed⟩
      exact ⟨_,.resume ext passed⟩

theorem Offer.unique (x : Offer p a ks) (y : Offer p b fs) : a = b ∧ ks = fs := by
  induction x generalizing b fs with
  | action => cases y; exact ⟨rfl,rfl⟩
  | bind _ ih =>
    cases y with
    | bind seen => obtain ⟨rfl,rfl⟩ := ih seen; exact ⟨rfl,rfl⟩
  | handle _ ih =>
    cases y with
    | handle seen => obtain ⟨rfl,rfl⟩ := ih seen; exact ⟨rfl,rfl⟩

theorem poll_iff (physical : Physical slots loans initial s h)
    (active : Typed I [] d s p A t) (seen : Offer p a ks) :
    (∃ next, Move P g loans ⟨.active p,c,h⟩ (.io (.poll b r)) next) ↔
      b = a ∧ Installed.Permitted loans h.ledger a r := by
  obtain ⟨_,valid,_⟩ := seen.cut active
  constructor
  · rintro ⟨_,move⟩
    cases move with
    | poll other obs =>
      obtain ⟨rfl,rfl⟩ := seen.unique other
      exact ⟨rfl,(physical.permitted valid r).mp (by rw [obs]; rfl)⟩
  · rintro ⟨rfl,ok⟩
    obtain ⟨_,obs⟩ := Option.isSome_iff_exists.mp ((physical.permitted valid r).mpr ok)
    exact ⟨_,.poll seen obs⟩

end Koto.Kernel
