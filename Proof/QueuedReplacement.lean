import Proof.BufferedSchedule
import Proof.HandlerCut

/-! Open experiments on a finite wired role at a cut. A known prefix on
each incoming FIFO constrains future receives; the role still executes them. -/
namespace Koto.Link.QueuedReplacement
open Sequence (Value)
open Buffered (incoming)

abbrev Inbox := Nat → List Value

structure View where
  frontier : HandlerCut.Frontier
  offer : Option Offer
  state : Sequence.State
  deriving DecidableEq

def view (c : Endpoint) : View := ⟨HandlerCut.frontier c.program, c.offer, c.state⟩

def permits (k : Inbox) : Port → Bool
  | .recv i v => (k i).head?.all (· == v)
  | _ => true

def remaining (k : Inbox) : Port → Inbox
  | .recv i _ => fun j => if j = i then (k j).tail else k j
  | _ => k

def Admits (k : Inbox) : List Port → Prop
  | [] => True
  | p :: ps => permits k p = true ∧ Admits (remaining k p) ps

private def step (k : Inbox) (c : Endpoint) (p : Port) :=
  if permits k p then tick c p else none

/-- Each experiment presents committed ports in order and inspects the
current offer or return and the actual source state. -/
def observe (k : Inbox) (c : Endpoint) : List Port → Option View
  | [] => some (view c)
  | p :: ps => (step k c p).bind fun d => observe (remaining k p) d ps

def Equivalent (k : Inbox) (c d : Endpoint) := ∀ w, observe k c w = observe k d w

def ports : Option Offer → List Port
  | none => []
  | some .localAction => [.localAction]
  | some (.send i v) => [.send i v]
  | some (.recv i) => [.recv i .unit, .recv i (.bool false), .recv i (.bool true)]

private theorem committed {k c p t} (h : step k c p = some t) : tick c p = some t := by
  unfold step at h
  split at h <;> simp_all

private theorem listed {k c p t} (h : step k c p = some t) : p ∈ ports c.offer := by
  rw [offer_of_tick (committed h)]
  cases p with
  | localAction | send => simp [Port.offer,ports]
  | recv i v => cases v with
    | unit => simp [Port.offer,ports]
    | bool b => cases b <;> simp [Port.offer,ports]

private theorem smaller {k c p t} (h : step k c p = some t) : t.program.depth < c.program.depth := by
  have lt {a b : Branch.Config} {r} (st : Branch.Step a r b) (ok : r.observation.control = .ok) :
      b.program.depth < a.program.depth := by
    cases st with
    | commit => simp [Branch.Program.depth]
    | @receive _ _ _ _ _ bit _ => cases bit <;> simp [Branch.Program.depth] <;> omega
    | wait _ pending => contradiction
  exact lt (tick_source (committed h)) rfl

theorem tick_smaller {c p t} (h : tick c p = some t) :
    t.program.depth < c.program.depth := by
  apply smaller (k := fun _ => []) (p := p)
  have allow : permits (fun _ => []) p = true := by cases p <;> rfl
  simpa only [step,allow,ite_true] using h

def nextPair (k : Inbox) : Option Endpoint → Option Endpoint → Prop
  | none, none => True
  | some c, some d => Equivalent k c d
  | _, _ => False

private theorem after_port (k : Inbox) (c d : Endpoint) (p : Port) :
    (∀ ps, observe k c (p :: ps) = observe k d (p :: ps)) ↔
      permits k p = false ∨ nextPair (remaining k p) (tick c p) (tick d p) := by
  cases allow : permits k p with
  | false => simp [observe,step,allow]
  | true =>
    cases l : tick c p <;> cases r : tick d p
    · simp [observe,step,allow,l,r,nextPair]
    · constructor
      · intro same
        have bad := same []
        simp [observe,step,allow,l,r] at bad
      · simp [nextPair]
    · constructor
      · intro same
        have bad := same []
        simp [observe,step,allow,l,r] at bad
      · simp [nextPair]
    · simp [observe,step,allow,l,r,nextPair,Equivalent]

/-- To agree on every experiment the two roles must agree here, and
each offered port must be excluded by the queue or have agreeing tails. -/
theorem unfold_iff (k : Inbox) (c d : Endpoint) :
    Equivalent k c d ↔ view c = view d ∧ ∀ p ∈ ports c.offer,
      permits k p = false ∨ nextPair (remaining k p) (tick c p) (tick d p) := by
  constructor
  · exact fun eq => ⟨Option.some.inj (eq []),fun p _ => (after_port ..).mp (fun ps => eq (p::ps))⟩
  · rintro ⟨now,rest⟩ (_ | ⟨p,ps⟩)
    · exact congrArg some now
    by_cases mem : p ∈ ports c.offer
    · exact (after_port ..).mpr (rest p mem) ps
    have sameOffer : c.offer = d.offer := congrArg View.offer now
    cases left : step k c p with
    | some t => exact False.elim (mem (listed left))
    | none =>
      cases right : step k d p with
      | some t => exact False.elim (mem (sameOffer ▸ listed right))
      | none => simp [observe,left,right]

private inductive Trial (P : Prop) (Bad : List Port → Prop) where
  | same (proof : P)
  | different (word : List Port) (proof : Bad word)

private def allPorts {P : Port → Prop} {Bad} (check : ∀ p, Trial (P p) Bad) :
    (ps : List Port) → Trial (∀ p ∈ ps, P p) Bad
  | [] => .same (by simp)
  | p :: ps =>
    match check p with
    | .different w h => .different w h
    | .same head => match allPorts check ps with
      | .different w h => .different w h
      | .same rest => .same (by simpa only [List.forall_mem_cons] using And.intro head rest)

private abbrev Result (k : Inbox) (c d : Endpoint) :=
  Trial (Equivalent k c d) (fun w => observe k c w ≠ observe k d w)

private def compareOffers (k : Inbox) (c d : Endpoint)
    (child : ∀ p x y, step k c p = some x → step k d p = some y → Result (remaining k p) x y) :
    Result k c d := by
  if identical : c = d then exact .same (fun _ => identical ▸ rfl)
  else if head : view c = view d then
    let inspect (p : Port) : Trial (∀ w, observe k c (p::w) = observe k d (p::w))
        (fun w => observe k c w ≠ observe k d w) := by
      match left : step k c p, right : step k d p with
      | none, none => exact .same (by simp [observe,left,right])
      | some x, none => exact .different [p] (by simp [observe,left,right])
      | none, some y => exact .different [p] (by simp [observe,left,right])
      | some x, some y => match child p x y left right with
        | .same h => exact .same (fun w => by simpa [observe,left,right] using h w)
        | .different w h => exact .different (p::w) (by simpa [observe,left,right] using h)
    match allPorts inspect (ports c.offer) with
    | .different w h => exact .different w h
    | .same all =>
      apply Trial.same
      intro w
      cases w with
      | nil => exact congrArg some head
      | cons p w =>
        by_cases mem : p ∈ ports c.offer
        · exact all p mem w
        · have sameOffer : c.offer = d.offer := congrArg View.offer head
          cases left : step k c p with
          | some x => exact False.elim (mem (listed left))
          | none =>
            cases right : step k d p with
            | some y => exact False.elim (mem (sameOffer ▸ listed right))
            | none => simp [observe,left,right]
  else exact .different [] (by simpa [observe] using head)

private def compareDepth : (n : Nat) → (k : Inbox) → (c d : Endpoint) → c.program.depth ≤ n → Result k c d
  | 0, k, c, d, bound => compareOffers k c d fun _ _ _ left _ => by
    have := smaller left
    omega
  | n+1, k, c, d, bound => compareOffers k c d fun p x y left _ =>
    compareDepth n (remaining k p) x y (by have := smaller left; omega)

/-- Compare two finite roles at the same cut. A difference supplies the
ports and payloads that expose it. All comparisons run before installation. -/
def distinguish (k : Inbox) (c d : Endpoint) : Option (List Port) :=
  match compareDepth c.program.depth k c d (Nat.le_refl _) with
  | .same _ => none
  | .different w _ => some w

theorem indistinguishable_iff : distinguish k c d = none ↔ Equivalent k c d := by
  unfold distinguish
  cases compareDepth c.program.depth k c d (Nat.le_refl _) with
  | same h => simp [h]
  | different w h => exact ⟨by simp, fun eq => False.elim (h (eq w))⟩

theorem distinguishes (h : distinguish k c d = some w) : observe k c w ≠ observe k d w := by
  unfold distinguish at h
  generalize he : compareDepth c.program.depth k c d (Nat.le_refl _) = result at h
  cases result with
  | same => contradiction
  | different _ diff => cases h; exact diff

theorem observe_replay {k w} (h : Admits k w) (c : Endpoint) :
    observe k c w = (replayPorts c w).map view := by
  induction w generalizing k c with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨head, tail⟩ := h
    simp only [observe, step, head, ↓reduceIte, replayPorts]
    cases he : tick c p with
    | none => rfl
    | some next => exact ih tail next

private theorem admits_of_observed {k c w v} (h : observe k c w = some v) : Admits k w := by
  induction w generalizing k c with
  | nil => trivial
  | cons p ps ih =>
    obtain ⟨d,hit,rest⟩ := Option.bind_eq_some_iff.mp h
    exact ⟨by unfold step at hit; split at hit <;> simp_all, ih rest⟩

theorem witness_admitted (h : distinguish k c d = some w) : Admits k w := by
  have diff := distinguishes h
  cases left : observe k c w with
  | some => exact admits_of_observed left
  | none =>
    cases right : observe k d w with
    | some => exact admits_of_observed right
    | none => exact False.elim (diff (left.trans right.symm))

private theorem admits_weaken {k bigger : Inbox} (ext : ∀ i, (k i).IsPrefix (bigger i))
    (h : Admits bigger w) : Admits k w := by
  induction w generalizing k bigger with
  | nil => trivial
  | cons p ps ih =>
    obtain ⟨allowed,rest⟩ := h
    cases p with
    | localAction | send => exact ⟨rfl, ih ext rest⟩
    | recv i v =>
      obtain ⟨extra,eq⟩ := ext i
      constructor
      · cases hk : k i with
        | nil => simp [permits,hk]
        | cons x xs => simpa [permits,←eq,hk] using allowed
      · apply ih _ rest
        intro j
        by_cases same : j = i
        · subst j
          cases hk : k i with
          | nil => simp [remaining,hk]
          | cons x xs => exact ⟨extra, by simp [remaining,←eq,hk]⟩
        · simpa [remaining,same] using ext j

/-- A replacement certified with partial queue information remains valid
when more of the incoming words at that cut are revealed. -/
theorem more_information {k bigger : Inbox} (ext : ∀ i, (k i).IsPrefix (bigger i))
    (h : Equivalent k c d) : Equivalent bigger c d := by
  intro w
  by_cases ok : Admits bigger w
  · have weaker := admits_weaken ext ok
    simpa only [observe_replay ok,observe_replay weaker] using h w
  · have absent (e : Endpoint) : observe bigger e w = none := by
      cases he : observe bigger e w with
      | none => rfl
      | some => exact False.elim (ok (admits_of_observed he))
    rw [absent,absent]

private theorem admits_of_balance {k : Inbox} {w : List Port}
    (balanced : ∀ j, ∃ u v, k j ++ u = incoming j w ++ v) : Admits k w := by
  induction w generalizing k with
  | nil => trivial
  | cons p ps ih =>
    cases p with
    | localAction | send =>
      exact ⟨rfl, ih (fun j => by simpa [incoming,remaining] using balanced j)⟩
    | recv i value =>
      obtain ⟨u,v,eq⟩ := balanced i
      simp [incoming] at eq
      constructor
      · cases hk : k i with
        | nil => simp [permits,hk]
        | cons x xs =>
          rw [hk, List.cons_append] at eq
          simp [permits,hk,(List.cons.inj eq).1]
      · apply ih
        intro j
        by_cases h : j = i
        · subst j
          cases hk : k i with
          | nil => exact ⟨incoming i ps, [], by simp [remaining,hk]⟩
          | cons x xs =>
            rw [hk, List.cons_append] at eq
            exact ⟨u,v,by simpa [remaining,hk,incoming] using (List.cons.inj eq).2⟩
        · simpa [remaining,incoming,h,Ne.symm h] using balanced j

/-- New sends may extend the saved prefix. FIFO balance forces every
actual receiver history to be an admissible open experiment. -/
theorem admits_run {cap q t w} (wire : Buffered.drain cap q w = some t)
    (i : Nat) (k : Inbox) (known : ∀ j, (k j).IsPrefix (q (j,i))) :
    Admits k (Buffered.localWord i w) := by
  apply admits_of_balance
  intro j
  obtain ⟨rest,eq⟩ := known j
  exact ⟨rest ++ Buffered.sent (j,i) w, t (j,i), by
    rw [← List.append_assoc, eq, ← Buffered.received_local]
    exact Buffered.balance wire (j,i)⟩

/-- All roles may change together. At every successful schedule prefix,
the new room has exactly the old queues and the same observed roles. -/
theorem transfer {n} {cap : Buffered.Capacity} {s d f : Buffered.Room n}
    (queues : s.queues = d.queues) (k : Fin n → Inbox)
    (known : ∀ (i : Fin n) j, (k i j).IsPrefix (s.queues (j,i)))
    (agree : ∀ i, Equivalent (k i) (s.roles i) (d.roles i))
    (run : Buffered.Run cap s w f) :
    ∃ g, Buffered.Run cap d w g ∧ f.queues = g.queues ∧
      ∀ i, view (f.roles i) = view (g.roles i) := by
  obtain ⟨legal,wire,roles⟩ := (Buffered.run_iff ..).mp run
  let after (i : Fin n) := (replayPorts (d.roles i) (Buffered.localWord i w)).getD (d.roles i)
  have matched (i : Fin n) :
      replayPorts (d.roles i) (Buffered.localWord i w) = some (after i) ∧
      view (f.roles i) = view (after i) := by
    have h := agree i (Buffered.localWord i w)
    have ok := admits_run wire i (k i) (known i)
    rw [observe_replay ok, observe_replay ok, roles i] at h
    dsimp only [after]
    cases he : replayPorts (d.roles i) (Buffered.localWord i w) <;> simp_all
  exact ⟨⟨after,f.queues⟩,(Buffered.run_iff ..).mpr
    ⟨legal, queues ▸ wire, fun i => (matched i).1⟩, rfl, fun i => (matched i).2⟩

private theorem suffix {cap} {s f g : Buffered.Room n}
    (first : Buffered.Run cap s w f) (both : Buffered.Run cap s (w ++ z) g) :
    Buffered.Run cap f z g := by
  induction first with
  | nil => exact both
  | cons head _ ih =>
    cases both with | cons other tail =>
      cases head.unique other
      exact ih tail

/-- After any common history, both installations admit exactly the same
future schedules, including single turns that a full queue can block. -/
theorem futures {cap} {s d f g : Buffered.Room n} (queues : s.queues = d.queues)
    (k : Fin n → Inbox) (known : ∀ (i : Fin n) j, (k i j).IsPrefix (s.queues (j,i)))
    (agree : ∀ i, Equivalent (k i) (s.roles i) (d.roles i))
    (old : Buffered.Run cap s w f) (new : Buffered.Run cap d w g) (z) :
    (∃ t, Buffered.Run cap f z t) ↔ ∃ u, Buffered.Run cap g z u := by
  constructor
  · rintro ⟨t,run⟩
    obtain ⟨u,both,_,_⟩ := transfer queues k known agree (old.append run)
    exact ⟨u,suffix new both⟩
  · rintro ⟨u,run⟩
    obtain ⟨t,both,_,_⟩ := transfer queues.symm k (queues ▸ known)
      (fun i a => (agree i a).symm) (new.append run)
    exact ⟨t,suffix old both⟩

end Koto.Link.QueuedReplacement
