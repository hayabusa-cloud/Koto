import WeirRun

/-! Which physical effect must two installations agree on while a
route choice is in flight? The old and new producers can differ. -/
namespace Koto.TackDelta
open RippleClock RippleClock.Event RippleCut RipplePorts RippleExec

inductive Effect (A V W R : Type) where
  | post (dst : A) (cell : Nat) (word : W)
  | take (cell : Nat) (next : V) (receipt : R)
deriving DecidableEq

variable {A V W R : Type} [DecidableEq A] (p q : Program A V W R)
  {x y z : State A V W} {s : Seen (Event A)} {e : Event A} {o : Option R}

def effect : Event A → Effect A V W R
  | post r i => .post (p.dst r i) (address p (p.dst r i) r) (frame p r i)
  | take r i => .take (address p i r) (result p r i).1 (result p r i).2

theorem output (h : effect p e = effect q e) : reply p e = reply q e := by
  cases e with
  | post => rfl
  | take r i => exact congrArg some (Effect.take.inj h).2.2

theorem compute (rel : Related p x s) {r i w}
    (pc : x.pc i = 2*r+1) (data : x.inbox i (address p i r) = some w) :
    p.apply r i (x.localVal i) w = result p r i := by
  obtain ⟨_,rfl⟩ := (readAt _ _ _ rel r i pc w).mp data
  rw [rel.state,pc,show (2*r+1)/2 = r by omega]
  rfl

theorem emit (rel : Related p x s) {r i} (pc : x.pc i = 2*r) :
    p.send r i (x.localVal i) = frame p r i := by
  simp [rel.state,pc,frame]

/-- Compare effects only on the semantic input at this event. The
history and actual store need no reconstruction in the new program. -/
theorem copy (a : Related p x s) (b : Related q x s)
    (eq : effect p e = effect q e) (step : Step p x e y o) :
    Step q x e y o := by
  cases step with
  | send r i pc =>
    obtain ⟨d,c,w⟩ := Effect.post.inj eq
    have same : postAt p x r i = postAt q x r i := by
      unfold postAt
      simp only [emit p a pc,emit q b pc,c,w]
      rw [d]
    rw [same]
    exact .send _ _ pc
  | recv r i w pc data =>
    obtain ⟨addr,u,v⟩ := Effect.take.inj eq
    have data' := data
    rw [addr] at data'
    have pair := (compute p a pc data).trans
      ((Prod.ext u v).trans (compute q b pc data').symm)
    have same : takeAt p x r i w = takeAt q x r i w := by
      simp only [takeAt,pair,addr]
    rw [same,pair]
    exact .recv _ _ _ pc data'

theorem posted (a : Related p x s) (b : Related q x s) {r i}
    (pc : x.pc i = 2*r) (same : postAt p x r i = postAt q x r i) :
    effect p (post r i) = effect q (post r i) := by
  let d := p.dst r i
  let c := address p d r
  have cell := congrArg (fun t : State A V W => t.inbox d c) same
  have free : x.inbox d c = none :=
    freeAt _ _ _ a _ _ (preserve p a (.send _ _ pc)).1
  simp only [postAt,write,emit p a pc,emit q b pc] at cell
  rw [ite_eq_left (show d = p.dst r i ∧ c = address p (p.dst r i) r from ⟨rfl,rfl⟩),
    free] at cell
  split at cell
  next h =>
    exact congrArg (fun t : A × Nat × W => Effect.post t.1 t.2.1 t.2.2)
      (show (d,c,frame p r i) = (q.dst r i,address q (q.dst r i) r,frame q r i) from
        Prod.ext h.1 (Prod.ext h.2 (Option.some.inj cell)))
  contradiction

theorem taken (a : Related p x s) (b : Related q x s) {r i w v}
    (pc : x.pc i = 2*r+1)
    (wrote : x.inbox i (address p i r) = some w)
    (other : x.inbox i (address q i r) = some v)
    (same : takeAt p x r i w = takeAt q x r i v)
    (receipt : (p.apply r i (x.localVal i) w).2 = (q.apply r i (x.localVal i) v).2) :
    effect p (take r i) = effect q (take r i) := by
  have cell := congrArg (fun t : State A V W => t.inbox i (address p i r)) same
  have reg := congrArg (fun t : State A V W => t.localVal i) same
  simp only [takeAt,write,wrote,ite_true,true_and,eq_self] at cell
  simp only [takeAt,put,ite_true] at reg
  have addr : address p i r = address q i r := by
    apply Classical.byContradiction
    intro h
    rw [ite_eq_right h] at cell
    contradiction
  rw [compute p a pc wrote,compute q b pc other] at receipt reg
  simp only [effect,addr,reg,receipt]

theorem necessary (a : Related p x s) (b : Related q x s)
    (l : Step p x e y o) (right : Step q x e y o) : effect p e = effect q e := by
  cases l with
  | send r i pc =>
    generalize same : postAt p x r i = y' at right
    cases right
    exact posted p q a b pc same
  | recv r i w pc data =>
    generalize same : takeAt p x r i w = y' at right
    generalize val : (p.apply r i (x.localVal i) w).2 = u at right
    cases right with
    | recv _ _ v _ other => exact taken p q a b pc data other same val

end Koto.TackDelta
