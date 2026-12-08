import Proof.SurfaceTyping

/-! Synchronous composition of independently checked finite endpoints. A
    wiring fixes the peer of each local session action. The scheduler supplies
    an interleaving; the checker reconstructs both sides of every message. -/
namespace Koto.Link

open Sequence (Action Value State)
open Branch (Program Reply)

inductive Port where
  | localAction | send (peer : Nat) (v : Value) | recv (peer : Nat) (v : Value)
  deriving DecidableEq, Repr

inductive Event where
  | localAction (actor : Nat)
  | wire (sender recipient : Nat) (value : Value)
  deriving DecidableEq, Repr

def Event.legal (n : Nat) : Event → Bool
  | .localAction a => a < n
  | .wire a b _ => a < n && b < n && a != b

def Event.port (role : Nat) : Event → Option Port
  | .localAction a => if a = role then some .localAction else none
  | .wire a b v => if a = role then some (.send b v)
                   else if b = role then some (.recv a v) else none

def Port.bit : Port → Bool
  | .recv _ (.bool b) => b
  | _ => false

def Port.reply (p : Port) : Reply := ⟨⟨0, .ok⟩, p.bit⟩

def consume : Action → Port → List Nat → Option (List Nat)
  | .close, .localAction, ps | .release _, .localAction, ps => some ps
  | .send v, .send b w, p :: ps => if p = b ∧ v = w then some ps else none
  | .recv t, .recv a w, p :: ps => if p = a ∧ t = w.type then some ps else none
  | _, _, _ => none

structure Endpoint where
  program : Program
  state : State
  peers : List Nat
  deriving DecidableEq, Repr

def Endpoint.config (c : Endpoint) : Branch.Config := ⟨c.program, c.state⟩

private def commit (a : Action) (tail : Program) (p : Port) (s : State) (peers : List Nat) :
    Option Endpoint := do
  let rest ← consume a p peers
  let next ← a.advance s
  return ⟨tail, next, rest⟩

def tick (c : Endpoint) (p : Port) : Option Endpoint :=
  match c.program with
  | .pure _ => none
  | .seq a tail => commit a tail p c.state c.peers
  | .receive yes no =>
    commit (.recv .bool) (if p.reply.value then yes else no) p c.state c.peers

/-- What an endpoint fixes before a commitment. A receiver learns the payload
    from its peer. A sender has already determined it. -/
inductive Offer where
  | localAction | send (peer : Nat) (value : Value) | recv (peer : Nat)
  deriving DecidableEq

def Port.offer : Port → Offer
  | .localAction => .localAction
  | .send peer v => .send peer v
  | .recv peer _ => .recv peer

private def actionOffer : Action → List Nat → Option Offer
  | .release _, _ | .close, _ => some .localAction
  | .send v, p :: _ => some (.send p v)
  | .recv _, p :: _ => some (.recv p)
  | _, [] => none

private theorem offer_of_consume {a p ps rest} (h : consume a p ps = some rest) :
    actionOffer a ps = some p.offer := by
  cases a <;> cases p <;> cases ps <;> simp_all [consume, actionOffer, Port.offer]
  all_goals split at h <;> simp_all

def Endpoint.offer (c : Endpoint) : Option Offer :=
  match c.program with
  | .pure _ => none
  | .seq a _ => actionOffer a c.peers
  | .receive .. => actionOffer (.recv .bool) c.peers

theorem offer_of_tick {c p next} (h : tick c p = some next) :
    c.offer = some p.offer := by
  rcases c with ⟨pr, s, ps⟩
  cases pr <;> simp only [tick, commit, Bind.bind, Option.bind_eq_some_iff,
    pure, Option.some.injEq] at h
  case pure => contradiction
  all_goals exact offer_of_consume h.choose_spec.1

theorem tick_same_offer {c p q t u} (hp : tick c p = some t) (hq : tick c q = some u) :
    p.offer = q.offer :=
  Option.some.inj ((offer_of_tick hp).symm.trans (offer_of_tick hq))

theorem tick_source {c next : Endpoint} {p : Port} (h : tick c p = some next) :
    Branch.Step c.config p.reply next.config := by
  rcases c with ⟨pr, s, ps⟩
  cases pr <;> simp only [tick, commit, Bind.bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
  case pure => contradiction
  all_goals
    obtain ⟨rest, _, st, action, eq⟩ := h
    cases eq
    have ok := Sequence.Action.advance_iff.mp action
    first | exact .commit ok | exact .receive ok

def atRole (r : Nat) (c : Endpoint) (event : Event) : Option Endpoint :=
  match event.port r with
  | none => some c
  | some p => tick c p

def follow (r : Nat) (c : Endpoint) : List Event → Option Endpoint
  | [] => some c
  | event :: rest => (atRole r c event).bind (fun next => follow r next rest)

def replies (r : Nat) (events : List Event) : List Reply :=
  (events.filterMap (Event.port r)).map Port.reply

theorem follow_source {r c events last} (h : follow r c events = some last) :
    Branch.Run c.config (replies r events) last.config := by
  induction events generalizing c with
  | nil => cases h; exact .nil
  | cons e es ih =>
    obtain ⟨mid, step, tail⟩ := Option.bind_eq_some_iff.mp h
    cases port : e.port r with
    | none =>
      simp [atRole, port] at step
      subst mid
      simpa [replies, port] using ih tail
    | some p =>
      simp [atRole, port] at step
      simpa [replies, port] using Branch.Run.cons (tick_source step) (ih tail)

abbrev Network (n : Nat) := Fin n → Endpoint

inductive Run {n : Nat} : Network n → List Event → Network n → Prop where
  | nil : Run s [] s
  | cons (legal : e.legal n = true)
      (step : ∀ i : Fin n, atRole i (s i) e = some (mid i))
      (rest : Run mid es last) : Run s (e :: es) last

/-- Local checks against one ordered history are sufficient to construct a
    joint execution. Distinct endpoints synchronize on the very same value. -/
theorem compose_iff {n} (s last : Network n) (es : List Event) :
    Run s es last ↔ es.all (Event.legal n) = true ∧
      ∀ i : Fin n, follow i (s i) es = some (last i) := by
  constructor
  · intro h
    induction h with
    | nil => exact ⟨rfl, fun _ => rfl⟩
    | cons legal step _ ih =>
      exact ⟨by simp only [List.all_cons, legal, ih.1, Bool.and_self], fun i => by simp [follow, step i, ih.2 i]⟩
  · induction es generalizing s with
    | nil =>
      rintro ⟨_, h⟩
      have same : s = last := funext fun i => Option.some.inj (h i)
      subst last
      exact .nil
    | cons e es ih =>
      rintro ⟨legal, h⟩
      have parts := Bool.and_eq_true_iff.mp legal
      have middle (i : Fin n) := Option.bind_eq_some_iff.mp (h i)
      let mid : Network n := fun i => (middle i).choose
      exact .cons parts.1 (fun i => (middle i).choose_spec.1)
        (ih mid ⟨parts.2, fun i => (middle i).choose_spec.2⟩)

def Port.wireCost : Port → Nat
  | .localAction => 0
  | .send .. | .recv .. => 1

private theorem consume_cost {a p ps rest} (h : consume a p ps = some rest) :
    ps.length = rest.length + p.wireCost := by
  cases a <;> cases p <;> cases ps <;> simp_all [consume, Port.wireCost]
  all_goals split at h <;> simp_all

theorem tick_cost {c next p} (h : tick c p = some next) :
    c.peers.length = next.peers.length + p.wireCost := by
  rcases c with ⟨pr, s, ps⟩
  cases pr <;> simp only [tick, commit, Bind.bind, Option.bind_eq_some_iff,
    pure, Option.some.injEq] at h
  case pure => contradiction
  all_goals
    obtain ⟨rest, used, st, _, eq⟩ := h
    cases eq
    exact consume_cost used

/-- Each committed local wire slot accounts for one payload at its endpoint. -/
def wireUses (r : Nat) : List Event → Nat
  | [] => 0
  | e :: es => ((e.port r).map Port.wireCost).getD 0 + wireUses r es

theorem follow_cost {r c es last} (h : follow r c es = some last) :
    c.peers.length = last.peers.length + wireUses r es := by
  induction es generalizing c with
  | nil => cases h; rfl
  | cons e es ih =>
    obtain ⟨mid, step, tail⟩ := Option.bind_eq_some_iff.mp h
    have rest := ih tail
    cases port : e.port r with
    | none =>
      simp [atRole, port] at step
      subst mid
      simpa [wireUses, port] using rest
    | some p =>
      simp [atRole, port] at step
      have first := tick_cost step
      simp only [wireUses, port, Option.map_some, Option.getD_some]
      omega

theorem wire_sides (a b : Nat) (v : Value) (distinct : a ≠ b) :
    (Event.wire a b v).port a = some (.send b v) ∧
    (Event.wire a b v).port b = some (.recv a v) ∧
    ∀ r, r ≠ a → r ≠ b → (Event.wire a b v).port r = none := by
  refine ⟨by simp [Event.port], by simp [Event.port, distinct], ?_⟩
  intro r ha hb
  simp [Event.port, Ne.symm ha, Ne.symm hb]

/-- Either order of two disjoint commitments gives the same suffix, including
    rejection, at every local endpoint. -/
theorem disjoint_swap (r : Nat) (c : Endpoint) (a b : Event) (es : List Event)
    (disjoint : a.port r = none ∨ b.port r = none) :
    follow r c (a :: b :: es) = follow r c (b :: a :: es) := by
  rcases disjoint with h | h
  · simp only [follow, atRole, h, Option.bind_some]
  · simp only [follow, atRole, h, Option.bind_some]

theorem source_return {role es pr tree st peers v} (spec : Surface.specialize pr [] = some tree)
    (checked : follow role ⟨tree, st, peers⟩ es = some ⟨.pure v, ⟨[], none⟩, []⟩) :
    ∃ final env, Surface.Run ⟨pr, [], st⟩ (replies role es) ⟨final, env, ⟨[], none⟩⟩ ∧
      Surface.Returns final env v := by
  obtain ⟨final, env, run, related⟩ :=
    Surface.Specializes.source_run (follow_source checked) (Surface.specialize_sound spec)
  exact ⟨final, env, run, related.source_return⟩

end Koto.Link
