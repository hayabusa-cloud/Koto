import Std

/-! Finite sequencing with explicit resource and session frontiers.
    See correspondence.md for the source fragment and its assumptions. -/

namespace Koto.Sequence

inductive Ty where
  | unit
  | bool
  deriving DecidableEq, Repr

inductive Value where
  | unit
  | bool (value : Bool)
  deriving DecidableEq, Repr

def Value.type : Value → Ty
  | .unit => .unit
  | .bool _ => .bool

inductive Kind where
  | fd
  | buffer
  deriving DecidableEq, Repr

structure Resource where
  kind : Kind
  name : Nat
  deriving DecidableEq, Repr

inductive Session where
  | end
  | send (payload : Ty) (next : Session)
  | recv (payload : Ty) (next : Session)
  deriving DecidableEq, Repr

def Session.dual : Session → Session
  | .end => .end
  | .send t s => .recv t s.dual
  | .recv t s => .send t s.dual

structure State where
  owned : List Resource
  session : Option Session
  deriving DecidableEq, Repr

def State.WF (s : State) : Prop := s.owned.Nodup

inductive Action where
  | release (resource : Resource)
  | send (value : Value)
  | recv (payload : Ty)
  | close
  deriving DecidableEq, Repr

/-- Declarative action contracts; no physical host behavior is assumed here. -/
inductive Action.Valid : Action → State → State → Prop where
  | release (h : r ∈ rs) : Valid (.release r) ⟨rs, s⟩ ⟨rs.erase r, s⟩
  | send : Valid (.send v) ⟨rs, some (.send v.type s)⟩ ⟨rs, some s⟩
  | recv : Valid (.recv t) ⟨rs, some (.recv t s)⟩ ⟨rs, some s⟩
  | close : Valid .close ⟨rs, some .end⟩ ⟨rs, none⟩

/-- Executable action checking, separately related to `Action.Valid`. -/
def Action.advance (a : Action) (s : State) : Option State :=
  match a with
  | .release r =>
    if r ∈ s.owned then some { s with owned := s.owned.erase r } else none
  | .send v =>
    match s.session with
    | some (.send t next) =>
      if v.type = t then some { s with session := some next } else none
    | _ => none
  | .recv t =>
    match s.session with
    | some (.recv u next) =>
      if t = u then some { s with session := some next } else none
    | _ => none
  | .close =>
    match s.session with
    | some .end => some { s with session := none }
    | _ => none

inductive Program where
  | pure (value : Value)
  | seq (action : Action) (rest : Program)
  deriving DecidableEq, Repr

def Program.actions : Program → Nat
  | .pure _ => 0
  | .seq _ p => p.actions + 1

/-- Unrestricted result type and the exact residual resource/session state. -/
structure Result where
  type : Ty
  state : State
  deriving DecidableEq, Repr

inductive Typed : Program → State → Result → Prop where
  | pure : Typed (.pure v) s ⟨v.type, s⟩
  | seq : Action.Valid a s mid → Typed p mid out → Typed (.seq a p) s out

def infer : Program → State → Option Result
  | .pure v, s => some ⟨v.type, s⟩
  | .seq a p, s => (a.advance s).bind (infer p)

def check (p : Program) (s : State) : Option Result :=
  if s.owned.Nodup then infer p s else none

inductive Control where
  | ok
  | wouldBlock
  | errMore
  | fail (error : Nat)
  deriving DecidableEq, Repr

structure Observation where
  progress : Nat
  control : Control
  deriving DecidableEq, Repr

structure Config where
  program : Program
  state : State
  deriving DecidableEq, Repr

/-- An abstract action boundary: only witnessed commitment consumes an action.
    Waiting/failure here explicitly means no resource or session commitment. -/
inductive Step : Config → Observation → Config → Prop where
  | commit (valid : Action.Valid a s next) :
      Step ⟨.seq a p, s⟩ ⟨progress, .ok⟩ ⟨p, next⟩
  | wait {ctrl : Control} (pending : ctrl ≠ .ok) :
      Step ⟨.seq a p, s⟩ ⟨progress, ctrl⟩ ⟨.seq a p, s⟩

inductive Run : Config → List Observation → Config → Prop where
  | nil : Run c [] c
  | cons : Step c o mid → Run mid os last → Run c (o :: os) last

end Koto.Sequence
