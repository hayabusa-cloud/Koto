import Proof.Audit

/-! What must a recurring role keep before a replacement is selected?
A local observer gets a public address, a private tag and the current
command. The reference state is available only to the specification. -/
namespace Koto.Role.Notice

structure Model (X P A O : Type) where
  initial : X
  addr : X → P
  step : X → A → X
  emit : X → A → O
  visible : ∀ x y, addr x = addr y → ∀ a, addr (step x a) = addr (step y a)

structure Table (P A O M : Type) where
  initial : M
  step : P → M → A → M
  emit : P → M → A → O

namespace Model

variable {X P A O M : Type} (s : Model X P A O)

/-- All possible future responses, including the next command. -/
def profile (x : X) (w : List A) : A → O := s.emit (w.foldl s.step x)

inductive Live : X → Prop where
  | initial : Live s.initial
  | next : Live x → (a : A) → Live (s.step x a)

/-- An implementation may arrive at the same reference state with different
tags. It cannot inspect a history when choosing a successor. -/
inductive Paired (t : Table P A O M) : X → M → Prop where
  | initial : Paired t s.initial t.initial
  | next : Paired t x m → (a : A) → Paired t (s.step x a) (t.step (s.addr x) m a)

def Correct (t : Table P A O M) (allowed : P → M → Prop) :=
  ∀ x m, s.Paired t x m → allowed (s.addr x) m ∧ t.emit (s.addr x) m = s.emit x

/-- Code names are local to a public address. Only reachable profiles count. -/
def Fits (allowed : P → M → Prop) :=
  ∃ tag : X → M, ∀ x, s.Live x → allowed (s.addr x) (tag x) ∧
    ∀ y, s.Live y → s.addr x = s.addr y →
      (tag x = tag y ↔ s.profile x = s.profile y)

variable {s} {allowed : P → M → Prop} {t : Table P A O M}

theorem indistinguishable (ok : s.Correct t allowed)
    (hx : s.Paired t x m) (hy : s.Paired t y m) (same : s.addr x = s.addr y) :
    s.profile x = s.profile y := by
  funext w
  induction w generalizing x y m with
  | nil =>
    change s.emit x = s.emit y
    rw [← (ok _ _ hx).2, ← (ok _ _ hy).2, same]
  | cons a w ih =>
    have right := hy.next a
    rw [← same] at right
    exact ih (hx.next a) right (s.visible x y same a)

private theorem present (t : Table P A O M) (h : s.Live x) :
    ∃ m, s.Paired t x m := by
  induction h with
  | initial => exact ⟨_, .initial⟩
  | next _ a ih =>
    obtain ⟨_, hm⟩ := ih
    exact ⟨_, hm.next a⟩

/-- Normalize arbitrary path-dependent memory by selecting one reached tag
per address and profile. This selection is offline. -/
theorem necessary (ok : s.Correct t allowed) : s.Fits allowed := by
  classical
  letI : Nonempty M := ⟨t.initial⟩
  let names (p : P) (f : List A → A → O) (m : M) :=
    ∃ z, s.Paired t z m ∧ s.addr z = p ∧ s.profile z = f
  let tag x := Classical.epsilon (names (s.addr x) (s.profile x))
  have witness (u : X) (h : s.Live u) : names (s.addr u) (s.profile u) (tag u) := by
    obtain ⟨m, hm⟩ := present t h
    exact Classical.epsilon_spec (p := names (s.addr u) (s.profile u))
      ⟨m, u, hm, rfl, rfl⟩
  refine ⟨tag, fun x hx => ?_⟩
  obtain ⟨u, hu, px, fx⟩ := witness x hx
  refine ⟨px ▸ (ok _ _ hu).1, fun y hy p => ?_⟩
  constructor
  · intro e
    obtain ⟨v, hv, py, fy⟩ := witness y hy
    rw [← e] at hv
    exact fx.symm.trans ((indistinguishable ok hu hv (px.trans (p.trans py.symm))).trans fy)
  · intro e
    dsimp [tag]
    rw [p, e]

/-- Choose one representative per cell. Matching all suffixes forces the
successor profiles to agree, so the table stays correct after every step. -/
theorem sufficient (fits : s.Fits allowed) :
    ∃ t : Table P A O M, s.Correct t allowed := by
  classical
  obtain ⟨tag, good⟩ := fits
  letI : Nonempty X := ⟨s.initial⟩
  let cell (p : P) (m : M) (x : X) := s.Live x ∧ s.addr x = p ∧ tag x = m
  let rep p m := Classical.epsilon (cell p m)
  have witness (x : X) (hx : s.Live x) :
      cell (s.addr x) (tag x) (rep (s.addr x) (tag x)) :=
    Classical.epsilon_spec (p := cell (s.addr x) (tag x)) ⟨x, hx, rfl, rfl⟩
  have eq (x : X) (hx : s.Live x) :
      s.profile (rep (s.addr x) (tag x)) = s.profile x := by
    obtain ⟨hr, hp, hm⟩ := witness x hx
    exact ((good _ hr).2 x hx hp).mp hm
  let tab : Table P A O M := ⟨tag s.initial, fun p m a => tag (s.step (rep p m) a),
    fun p m => s.emit (rep p m)⟩
  have run (x : X) (m : M) (h : s.Paired tab x m) : s.Live x ∧ m = tag x := by
    induction h with
    | initial => exact ⟨.initial, rfl⟩
    | @next x m _ a ih =>
      obtain ⟨hx, rfl⟩ := ih
      obtain ⟨hr, hp, _⟩ := witness x hx
      refine ⟨hx.next a, ((good _ (hr.next a)).2 _ (hx.next a) (s.visible _ _ hp a)).mpr ?_⟩
      funext w
      exact congrFun (eq x hx) (a :: w)
  refine ⟨tab, fun x m h => ?_⟩
  obtain ⟨hx, rfl⟩ := run x m h
  exact ⟨(good _ hx).1, congrFun (eq x hx) []⟩

theorem exact_memory : (∃ t : Table P A O M, s.Correct t allowed) ↔ s.Fits allowed :=
  ⟨fun ⟨_, ok⟩ => necessary ok, sufficient⟩

#koto_audit exact_memory
end Model

inductive Phase (T : Type) where
  | idle
  | waiting (target : T) (afterNext : Nat)
  | done
  deriving DecidableEq

inductive Command (E T : Type) where
  | commit (event : E)
  | request (target : T)
  | cancel
  | pending

/-- A request can ask for any pure projection of the reference state.
The visible address must advance using just the address and committed input. -/
structure Menu (S P E T V : Type) where
  initial : S
  pc : S → P
  advance : S → E → S
  visible : ∀ x y, pc x = pc y → ∀ a, pc (advance x a) = pc (advance y a)
  read : T → S → V
  delay : T → Nat
  locked : T → Nat -- final commits during which cancellation is unavailable

namespace Menu
open Command Notice.Phase

variable {S P E T V : Type} (u : Menu S P E T V)

def stage (t : T) : Nat → Phase T
  | 0 => done
  | n+1 => waiting t n

def move : Phase T × S → Command E T → Phase T × S
  | (idle, x), request t => (stage t (u.delay t), x)
  | (idle, x), commit e => (idle, u.advance x e)
  | (waiting t n, x), commit e => (stage t n, u.advance x e)
  | (waiting t n, x), cancel => (if u.locked t ≤ n then idle else waiting t n, x)
  | z, _ => z

def reply : Phase T × S → Command E T → Option V
  | (idle, x), request t => if u.delay t = 0 then some (u.read t x) else none
  | (waiting t n, x), commit e => if n = 0 then some (u.read t (u.advance x e)) else none
  | _, _ => none

def system : Model (Phase T × S) (Phase T × P) (Command E T) (Option V) where
  initial := (idle, u.initial)
  addr z := (z.1, u.pc z.2)
  step := u.move
  emit := u.reply
  visible := by
    rintro ⟨p,x⟩ ⟨q,y⟩ same a
    obtain ⟨rfl,h⟩ := Prod.mk.inj same
    cases p <;> cases a <;> simp [move, h, u.visible _ _ h]

/-- Exact answer after a given number of further committed events. -/
def At (t : T) (n : Nat) (x y : S) :=
  ∀ w : List E, w.length = n → u.read t (w.foldl u.advance x) = u.read t (w.foldl u.advance y)

/-- The request could be made after any additional delay. -/
def Reserve (x y : S) :=
  ∀ t (w : List E), u.delay t ≤ w.length →
    u.read t (w.foldl u.advance x) = u.read t (w.foldl u.advance y)

/-- The only policy question visible at a phase is whether cancellation
is possible now. The window cannot reopen before delivery. -/
def canCancel (k : T → Nat) : Phase T → Prop
  | waiting t n => k t ≤ n
  | _ => False

def compareAt (cancelNow : Prop) : Phase T → S → S → Prop
  | idle, x, y => u.Reserve x y
  | waiting t n, x, y => u.At t (n+1) x y ∧ (cancelNow → u.Reserve x y)
  | done, _, _ => True

def Test (p : Phase T) := u.compareAt (canCancel u.locked p) p

variable {u} {x y : S} {p : Phase T} {t : T} {n : Nat}

private theorem later (h : u.Reserve x y) (e : E) :
    u.Reserve (u.advance x e) (u.advance y e) := by
  intro t w len
  exact h t (e :: w) (by simp; omega)

private theorem closed (h : u.Test p x y) (a : Command E T) :
    u.reply (p,x) a = u.reply (p,y) a ∧
    (u.move (p,x) a).1 = (u.move (p,y) a).1 ∧
    u.Test (u.move (p,x) a).1 (u.move (p,x) a).2 (u.move (p,y) a).2 := by
  cases p with
  | done => cases a <;> exact ⟨rfl, rfl, trivial⟩
  | idle =>
    change u.Reserve x y at h
    cases a with
    | pending | cancel => exact ⟨rfl, rfl, h⟩
    | commit e => exact ⟨rfl, rfl, later h e⟩
    | request t =>
      cases d : u.delay t with
      | zero =>
        have now : u.read t x = u.read t y := h t [] (by simp [d])
        simp [move, reply, stage, d, Test, compareAt, now]
      | succ n =>
        simp only [move, reply, d, Nat.succ_ne_zero, ↓reduceIte, stage, Test, compareAt]
        exact ⟨trivial, trivial, fun w hw => h t w (by simp [d, hw]), fun _ => h⟩
  | waiting t n =>
    change u.At t (n+1) x y ∧ (u.locked t ≤ n → u.Reserve x y) at h
    cases a with
    | pending | request => exact ⟨rfl, rfl, h⟩
    | cancel =>
      refine ⟨rfl,rfl,?_⟩
      by_cases c : u.locked t ≤ n
      · simpa only [move, c, ↓reduceIte, Test, compareAt] using h.2 c
      · simp [move, c, Test, compareAt, canCancel, h.1]
    | commit e =>
      cases n with
      | zero => exact ⟨congrArg some (h.1 [e] rfl), rfl, trivial⟩
      | succ n =>
        refine ⟨rfl, rfl, fun w len => h.1 (e :: w) (by simp [len]), fun c => later (h.2 (Nat.le.step c)) e⟩

theorem sound (h : u.Test p x y) :
    u.system.profile (p,x) = u.system.profile (p,y) := by
  funext w
  induction w generalizing p x y with
  | nil => exact funext (fun a => (closed h a).1)
  | cons a w ih =>
    obtain ⟨_, he, hs⟩ := closed h a
    change u.system.profile (u.move (p,x) a) w = u.system.profile (u.move (p,y) a) w
    cases l : u.move (p,x) a with
    | mk p' x' =>
      cases r : u.move (p,y) a with
      | mk q' y' =>
        simp only [l, r] at he hs
        subst q'
        exact ih hs

private theorem afterCommand {a b : Phase T × S}
    (h : u.system.profile a = u.system.profile b) (c : Command E T) :
    u.system.profile (u.move a c) = u.system.profile (u.move b c) := by
  funext w
  exact congrFun h (c :: w)

private theorem atDeadline
    (h : u.system.profile (waiting t n,x) = u.system.profile (waiting t n,y)) :
    u.At t (n+1) x y := by
  induction n generalizing x y with
  | zero =>
    intro w len
    obtain ⟨e,rfl⟩ := List.length_eq_one_iff.mp len
    exact Option.some.inj (congrFun (congrFun h []) (commit e))
  | succ n ih =>
    intro w len
    cases w with
    | nil => contradiction
    | cons e w =>
      exact ih (afterCommand h (commit e)) w (by simpa using len)

private theorem anyRequest
    (h : u.system.profile (idle,x) = u.system.profile (idle,y)) :
    u.Reserve x y := by
  intro t w
  induction w generalizing x y with
  | nil =>
    intro len
    have d : u.delay t = 0 := Nat.eq_zero_of_le_zero len
    have eq : u.reply (idle,x) (request t) = u.reply (idle,y) (request t) :=
      congrFun (congrFun h []) (request t)
    simpa [reply, d] using eq
  | cons e w ih =>
    intro len
    by_cases short : u.delay t ≤ w.length
    · exact ih (afterCommand h (commit e)) short
    · have d : u.delay t = w.length + 1 := by simp at len; omega
      have go := afterCommand h (request t)
      simp only [move, d, stage] at go
      exact atDeadline go (e :: w) rfl

/-- No bound on the number of earlier requests, cancellations or retries. -/
theorem exact_profile :
    u.system.profile (p,x) = u.system.profile (p,y) ↔ u.Test p x y := by
  refine ⟨fun h => ?_, sound⟩
  cases p with
  | done => trivial
  | idle => exact anyRequest h
  | waiting t n =>
    refine ⟨atDeadline h, fun c => ?_⟩
    change u.locked t ≤ n at c
    have go := afterCommand h cancel
    simp only [move, c, ↓reduceIte] at go
    exact anyRequest go

/-- When the target view is itself a deterministic state, agreement at
each deadline propagates. This need not hold for a displayed value. -/
theorem reserve_at_deadlines
    (stable : ∀ t a b, u.read t a = u.read t b →
      ∀ e, u.read t (u.advance a e) = u.read t (u.advance b e)) :
    u.Reserve x y ↔ ∀ t, u.At t (u.delay t) x y := by
  constructor
  · exact fun ready t w len => ready t w (Nat.le_of_eq len.symm)
  · intro deadlines t w len
    have suffix (a b : S) (eq : u.read t a = u.read t b) (v : List E) :
        u.read t (v.foldl u.advance a) = u.read t (v.foldl u.advance b) := by
      induction v generalizing a b with
      | nil => exact eq
      | cons e _ ih => exact ih _ _ (stable t a b eq e)
    have first := deadlines t (w.take (u.delay t)) (by simp [Nat.min_eq_left len])
    have both := suffix _ _ first (w.drop (u.delay t))
    simpa only [← List.foldl_append, List.take_append_drop] using both

/-- The host fixes a budget of allowed names at each public address.
Only the cancellation windows can change. -/
def relock (u : Menu S P E T V) (k : T → Nat) := {u with locked := k}

def Feasible {M : Type} (u : Menu S P E T V) (allowed : Phase T × P → M → Prop)
    (k : T → Nat) :=
  ∃ t : Table _ _ _ M, (u.relock k).system.Correct t allowed

/-- Erase earlier requests by replaying just the commits. Even a cancellation
unavailable under the new policy leads to a reachable idle state. -/
private theorem replay (k : T → Nat) {z} (h : u.system.Live z) :
    (u.relock k).system.Live z ∧ (u.relock k).system.Live (idle,z.2) := by
  induction h with
  | initial => exact ⟨.initial, .initial⟩
  | @next z _ a ih =>
    obtain ⟨p,x⟩ := z
    obtain ⟨here, free⟩ := ih
    cases p with
    | done => exact ⟨here, free⟩
    | idle =>
      cases a with
      | commit e => exact ⟨here.next (commit e), free.next (commit e)⟩
      | request t => exact ⟨here.next (request t), free⟩
      | _ => exact ⟨here, free⟩
    | waiting t n =>
      cases a with
      | commit e => exact ⟨here.next (commit e), free.next (commit e)⟩
      | cancel =>
        by_cases c : u.locked t ≤ n
        · simp only [system, move, c, ↓reduceIte]; exact ⟨free, free⟩
        · simp only [system, move, c, ↓reduceIte]; exact ⟨here, free⟩
      | _ => exact ⟨here, free⟩

variable {M : Type} {allowed : Phase T × P → M → Prop}

def Local (u : Menu S P E T V) (allowed : Phase T × P → M → Prop)
    (p : Phase T) (cancelNow : Prop) :=
  ∃ name : S → M, ∀ x, u.system.Live (p,x) →
    allowed (p, u.pc x) (name x) ∧ ∀ y, u.system.Live (p,y) → u.pc x = u.pc y →
      (name x = name y ↔ u.compareAt cancelNow p x y)

/-- Two local tests per phase suffice for all policies. Reachability in
both tests comes from the same reference machine, with its original locks. -/
theorem two_tests {k : T → Nat} :
    u.Feasible allowed k ↔ ∀ p, u.Local allowed p (canCancel k p) := by
  have result (p : Phase T) (x y : S) :
      (u.relock k).system.profile (p,x) = (u.relock k).system.profile (p,y) ↔
        u.compareAt (canCancel k p) p x y := by
    rw [exact_profile]
    cases p <;> rfl
  unfold Feasible
  rw [Model.exact_memory]
  constructor
  · rintro ⟨tag, ok⟩ p
    refine ⟨fun x => tag (p,x), fun x hx => ?_⟩
    have good := ok (p,x) (replay k hx).1
    exact ⟨good.1, fun y hy side =>
      (good.2 (p,y) (replay k hy).1 (Prod.ext rfl side)).trans (result p x y)⟩
  · intro checks
    refine ⟨fun z => Classical.choose (checks z.1) z.2, ?_⟩
    rintro ⟨p,x⟩ hx
    have good := Classical.choose_spec (checks p) x (replay u.locked hx).1
    refine ⟨good.1, ?_⟩
    rintro ⟨q,y⟩ hy eq
    obtain ⟨rfl, side⟩ := Prod.mk.inj eq
    exact (good.2 y (replay u.locked hy).1 side).trans (result p x y).symm

/-- Pick each target's window from any feasible policy. The resulting
policy fits the very same budget. The successor table is synthesized anew. -/
theorem combine (base : ∃ j, u.Feasible allowed j) {k : T → Nat}
    (pick : ∀ t, ∃ j, u.Feasible allowed j ∧ j t = k t) :
    u.Feasible allowed k := by
  apply two_tests.mpr
  intro p
  obtain ⟨b, hb⟩ := base
  cases p with
  | idle => exact two_tests.mp hb idle
  | done => exact two_tests.mp hb done
  | waiting t n =>
    obtain ⟨j, hj, agree⟩ := pick t
    simpa only [canCancel, agree] using two_tests.mp hj (waiting t n)

private theorem least {f : Nat → Prop} (existsN : ∃ n, f n) :
    ∃ n, f n ∧ ∀ m, f m → n ≤ m := by
  obtain ⟨n, h⟩ := existsN
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases smaller : ∃ m, m < n ∧ f m
    · obtain ⟨m, lt, hm⟩ := smaller
      exact ih m lt hm
    · exact ⟨n, h, fun m hm => Nat.le_of_not_lt fun lt => smaller ⟨m, lt, hm⟩⟩

/-- If any policy fits, one policy permits every cancellation permitted by
any fitting policy. This holds for an arbitrary set of targets. -/
theorem widest (base : ∃ j, u.Feasible allowed j) :
    ∃ k, u.Feasible allowed k ∧ ∀ j, u.Feasible allowed j → ∀ t, k t ≤ j t := by
  let possible (t : T) (n : Nat) := ∃ j, u.Feasible allowed j ∧ j t = n
  have existsN (t : T) : ∃ n, possible t n := by
    obtain ⟨j, ok⟩ := base
    exact ⟨j t, j, ok, rfl⟩
  let k (t : T) := Classical.choose (least (existsN t))
  have best (t : T) := Classical.choose_spec (least (existsN t))
  exact ⟨k, combine base (fun t => (best t).1),
    fun j ok t => (best t).2 (j t) ⟨j, ok, rfl⟩⟩

#koto_audit two_tests
#koto_audit combine
#koto_audit widest

/-- An old observation that disappears for one event can return later.
Both histories are reachable. Requesting immediately misses the distinction. -/
private def alternating : Menu (Bool × Bool) Unit Bool Unit Bool where
  initial := (false,false)
  pc _ := ()
  advance x b := (x.2, x.1 ^^ b)
  visible := by intros; rfl
  read _ x := x.1
  delay _ := 1
  locked _ := 0

theorem later_request :
    let a := alternating.initial
    let b := alternating.advance (alternating.advance a true) false
    alternating.At () 1 a b ∧ ¬alternating.Reserve a b := by
  constructor
  · intro w n
    obtain ⟨_,rfl⟩ := List.length_eq_one_iff.mp n
    rfl
  · intro h
    have bad : false = true := h () [false,false] (by decide)
    contradiction

#koto_audit exact_profile
#koto_audit reserve_at_deadlines
#koto_audit later_request
end Menu

/-- The compact role and its replacement have seen the same polls since
entry. The tracked address and tag recover the replacement's exact state. -/
structure Cut (a b : Branch.Code) (t : History.Table) (past : List Poll)
    (offers : List Nat) (d : History.State) (j : Nat) : Prop where
  compact : run (target a) 0 past = some (offers,d.1)
  replacement : run (target b) 0 past = some (offers,j)
  destination : History.resume t d = some j

namespace Cut
variable {a b : Branch.Code} {t : History.Table}

theorem entry (ok : History.check a b t = true) : Cut a b t [] [] (0,0) 0 := by
  simp only [History.check, Bool.and_eq_true] at ok
  exact ⟨rfl,rfl,eq_of_beq ok.1.1⟩

/-- Between exact handoffs either role can undergo ordinary checked changes.
Their final cursors can differ. The tracker still selects the address the
replacement would have reached by running from the start. -/
theorem advance (ok : History.check a b t = true) {past offers d j}
    (atCut : Cut a b t past offers d j) (cmds : List Live.Command) :
    ∃ ops e k u v,
      Live.drive (a,d.1) cmds = some (ops,u) ∧
      Live.drive (b,j) cmds = some (ops,v) ∧
      run (History.step a t) d (Live.polls cmds) = some (ops,e) ∧
      Cut a b t (past ++ Live.polls cmds) (offers ++ ops) e k := by
  obtain ⟨ops,e,k,left,track,right,hit⟩ := History.suffix ok atCut.destination (Live.polls cmds)
  obtain ⟨u,old⟩ := Live.replay cmds left
  obtain ⟨v,new⟩ := Live.replay cmds right
  exact ⟨ops,e,k,u,v,old,new,track,Network.run_append atCut.compact left,
    Network.run_append atCut.replacement right,hit⟩

#koto_audit entry
#koto_audit advance

/-- Future offers identify an address if no two addresses can answer
every poll sequence alike. -/
def Separated (a : Branch.Code) : Prop :=
  ∀ i k, (∀ qs, Change.Agree a a (i,k) qs) → i = k

open Recursive (Matches)

/-- When can any matching implementation and any matching return to
the original role recover its exact address? The reference must be
able to answer every input, as it can at a checked history cell. -/
theorem projection_iff (a : Branch.Code) :
    Separated a ↔ ∀ i (c : Live.Cursor) k,
      (∀ qs, ∃ ops j, run (target a) i qs = some (ops,j)) →
      Matches a i c → Matches c.1 c.2 (a,k) → i = k := by
  constructor
  · intro separate i c k total active back
    apply separate i k
    intro qs
    obtain ⟨ops,j,left⟩ := total qs
    obtain ⟨u,mid⟩ := active qs ops j left
    obtain ⟨v,right⟩ := back qs ops u mid
    exact ⟨ops,j,v,left,right⟩
  · intro recover i k agree
    refine recover i (a,i) k ?_ (Matches.refl a i) ?_
    · intro qs
      obtain ⟨ops,j,_,left,_⟩ := agree qs
      exact ⟨ops,j,left⟩
    · intro qs ops j left
      obtain ⟨_,_,v,first,last⟩ := agree qs
      obtain ⟨rfl,_⟩ := Prod.mk.inj (Option.some.inj (first.symm.trans left))
      exact ⟨v,last⟩

/-- Each compact row groups exactly the destinations with the same
future offers. Different tags in a row can still record different pasts. -/
theorem same_row_iff (ok : History.check a b t = true) (separate : Separated a)
    {d e : History.State} {j k : Nat}
    (first : History.resume t d = some j) (second : History.resume t e = some k) :
    d.1 = e.1 ↔ ∀ qs, Change.Agree b b (j,k) qs := by
  constructor
  · intro eq qs
    obtain ⟨_,_,u,left,_,x,_⟩ := History.suffix ok first qs
    obtain ⟨_,_,v,right,_,y,_⟩ := History.suffix ok second qs
    rw [eq] at left
    obtain ⟨rfl,_⟩ := Prod.mk.inj (Option.some.inj (left.symm.trans right))
    exact ⟨_,u,v,x,y⟩
  · intro same
    apply separate
    intro qs
    obtain ⟨_,u,_,left,_,x,_⟩ := History.suffix ok first qs
    obtain ⟨_,v,_,right,_,y,_⟩ := History.suffix ok second qs
    obtain ⟨_,_,_,p,q⟩ := same qs
    obtain ⟨rfl,_⟩ := Prod.mk.inj (Option.some.inj (x.symm.trans p))
    obtain ⟨rfl,_⟩ := Prod.mk.inj (Option.some.inj (y.symm.trans q))
    exact ⟨_,u.1,v.1,left,right⟩

/-- A present row of an ordinary return table supplies a projection. -/
theorem return_matches {g : Branch.Code} {r bad : Change.Relation}
    {rows : List Change.Row} {i k : Nat} {path : Bits}
    (ok : Change.check g a r rows bad = true) (row : rows[i]? = some (some (k,path))) :
    Matches g i (a,k) := by
  intro qs ops j act
  obtain ⟨_,_,u,left,right,_⟩ := (Change.safe ok row).2 qs
  obtain ⟨rfl,_⟩ := Prod.mk.inj (Option.some.inj (left.symm.trans act))
  exact ⟨u,right⟩

variable {past : List Poll} {offers : List Nat} {d : History.State} {j : Nat}

/-- Ordinary changes preserve matching by Matches.install. An exact
installation at the decoded destination also preserves it. -/
theorem resume_matches (ok : History.check a b t = true)
    (atCut : Cut a b t past offers d j) : Matches a d.1 (b,j) := by
  intro qs ops i act
  obtain ⟨_,_,k,left,_,right,_⟩ := History.suffix ok atCut.destination qs
  obtain ⟨rfl,_⟩ := Prod.mk.inj (Option.some.inj (left.symm.trans act))
  exact ⟨k,right⟩

/-- Project before polling the active cursor. A checked return row
supplies back without installing the original graph. Updating the
private tag reads just the projected cell and the current poll. -/
theorem projected_poll (ok : History.check a b t = true) (separate : Separated a)
    (atCut : Cut a b t past offers d j) {c : Live.Cursor} {i : Nat}
    (active : Matches a d.1 c) (back : Matches c.1 c.2 (a,i)) (q : Poll) :
    i = d.1 ∧ ∃ op u e k,
      target c.1 q c.2 = some (op,u) ∧
      (History.read t (i,d.2)).map (fun cell => History.update cell d.2 q) = some e.2 ∧
      Matches a e.1 (c.1,u) ∧ Cut a b t (past ++ [q]) (offers ++ [op]) e k := by
  have addr : d.1 = i := by
    refine (projection_iff a).mp separate _ _ _ ?_ active back
    intro qs
    obtain ⟨ops,e,_,left,_⟩ := History.suffix ok atCut.destination qs
    exact ⟨ops,e.1,left⟩
  subst i
  obtain ⟨ops,e,k,left,track,right,hit⟩ := History.suffix ok atCut.destination [q]
  obtain ⟨op,w,tail,action,rest,rfl⟩ := Live.run_cons left
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj rest)
  obtain ⟨u,step,next⟩ := active.poll action
  refine ⟨rfl,op,u,e,k,step,?_,next,Network.run_append atCut.compact left,
    Network.run_append atCut.replacement right,hit⟩
  have move : History.step a t q d = some (op,e) := by
    cases h : History.step a t q d with
    | none => simp [run,h] at track
    | some pair =>
      obtain ⟨_,_⟩ := pair
      simpa [run,h] using track
  obtain ⟨cell,hcell,tail⟩ := Option.bind_eq_some_iff.mp move
  obtain ⟨⟨_,_⟩,_,eq⟩ := Option.bind_eq_some_iff.mp tail
  rw [hcell]
  exact congrArg (fun p => some p.2.2) (Option.some.inj eq)

#koto_audit projection_iff
#koto_audit same_row_iff
#koto_audit return_matches
#koto_audit resume_matches
#koto_audit projected_poll
end Cut

open Notice.Phase Command

inductive Request where
  | score
  | panel
  deriving DecidableEq

open Request

private def legal : Phase Request → Prop
  | waiting score _ => False
  | waiting panel n => n ≤ 1
  | _ => True

private theorem reachable {S P E V : Type} {u : Menu S P E Request V}
    (fast : u.delay score = 0) (slow : u.delay panel = 2) {z}
    (h : u.system.Live z) : legal z.1 := by
  induction h with
  | initial => trivial
  | @next z _ a ih =>
    obtain ⟨p,x⟩ := z
    change legal p at ih
    change legal (u.move (p,x) a).1
    cases p with
    | idle =>
      cases a with
      | request t => cases t <;> simp [Menu.move, fast, slow, Menu.stage, legal]
      | _ => trivial
    | done => cases a <;> trivial
    | waiting t n =>
      cases t with
      | score => exact False.elim ih
      | panel =>
        cases a with
        | cancel => by_cases c : u.locked panel ≤ n <;> simp [Menu.move, c, legal] at ih ⊢ <;> assumption
        | request | pending => exact ih
        | commit =>
          change n ≤ 1 at ih
          cases n <;> simp [Menu.move, Menu.stage, legal] <;> omega

/-! The keeper changes sides on a goal, so its entry address gives the low
bit of the score. A scoreboard reads both bits immediately. A replay panel
asks for the most recent two verdicts after two further kicks. -/
namespace Keeper

structure History where
  side : Bool
  high : Bool
  prev : Bool
  last : Bool
  deriving DecidableEq

def kick (x : History) (goal : Bool) : History :=
  ⟨x.side ^^ goal, x.high ^^ (x.side && goal), x.last, goal⟩

def menu (lock : Nat) : Menu History Bool Bool Request (Bool × Bool) where
  initial := ⟨false,false,false,false⟩
  advance := kick
  pc := History.side
  visible := by intro x y h a; simp [kick, h]
  read
    | score, x => (x.high, x.side)
    | panel, x => (x.prev, x.last)
  delay
    | score => 0
    | panel => 2
  locked _ := lock

/-- The compact keeper's four rows. The verdict advances the side only
when the receive commits. The driver also checks the generated artifact. -/
def code : Branch.Code :=
  [.action (.send (.bool false)) 1, .receive 2 0,
   .action (.send (.bool true)) 3, .receive 0 2]

def pc (side : Bool) := if side then 2 else 0

private def probe : List Poll := [⟨true,false⟩,⟨false,false⟩]

private theorem in_range {i j ops} (h : run (target code) i probe = some (ops,j)) :
    i < 4 := by
  obtain ⟨_,_,_,step,_⟩ := Live.run_cons h
  obtain ⟨_,row,_⟩ := Option.map_eq_some_iff.mp step
  simpa [EndpointTarget.table, code] using (List.getElem?_eq_some_iff.mp row).choose

/-- The two waiting addresses both offer a receive. After a save
they offer different dives. Two offers suffice for all four addresses. -/
theorem separated : Cut.Separated code := by
  have distinct : ∀ i j : Fin 4,
      (run (target code) i.val probe).map Prod.fst =
      (run (target code) j.val probe).map Prod.fst → i.val = j.val := by decide +kernel
  intro i j same
  obtain ⟨ops,u,v,left,right⟩ := same probe
  exact distinct ⟨i,in_range left⟩ ⟨j,in_range right⟩ (by simp [left,right])

#koto_audit separated

theorem address (x : History) (goal : Bool) :
    target code ⟨false,goal⟩ (pc x.side) = some (4 + x.side.toNat, pc x.side) ∧
    target code ⟨true,false⟩ (pc x.side) = some (4 + x.side.toNat, pc x.side + 1) ∧
    target code ⟨false,goal⟩ (pc x.side + 1) = some (7, pc x.side + 1) ∧
    target code ⟨true,goal⟩ (pc x.side + 1) = some (7, pc (kick x goal).side) := by
  simp only [kick]
  cases x.side <;> cases goal <;> decide +kernel

private theorem score_eq {x y : History} (h : (x.high, x.side) = (y.high, y.side))
    (w : List Bool) :
    let a := w.foldl kick x
    let b := w.foldl kick y
    (a.high, a.side) = (b.high, b.side) := by
  induction w generalizing x y with
  | nil => exact h
  | cons e w ih =>
    obtain ⟨e₁,e₂⟩ := Prod.mk.inj h
    exact ih (x := kick x e) (y := kick y e) (by simp [kick, e₁, e₂])

private theorem panel_eq {x y : History} (h : (x.prev, x.last) = (y.prev, y.last))
    (w : List Bool) :
    let a := w.foldl kick x
    let b := w.foldl kick y
    (a.prev, a.last) = (b.prev, b.last) := by
  induction w generalizing x y with
  | nil => exact h
  | cons e w ih =>
    exact ih (x := kick x e) (y := kick y e) (by simp [kick, (Prod.mk.inj h).2])

private theorem forget (x y : History) (w : List Bool) (len : 2 ≤ w.length) :
    let a := w.foldl kick x
    let b := w.foldl kick y
    (a.prev, a.last) = (b.prev, b.last) := by
  match w with
  | [] | [_] => contradiction
  | a :: b :: ws =>
    exact panel_eq (x := kick (kick x a) b) (y := kick (kick y a) b) rfl ws

variable {lock : Nat} {x y : History}

theorem idle_iff (side : x.side = y.side) :
    (menu lock).Reserve x y ↔ x.high = y.high := by
  constructor
  · intro h
    exact (Prod.mk.inj (h score [] (Nat.le_refl 0))).1
  · intro h t w len
    cases t with
    | score => exact score_eq (x := x) (y := y) (Prod.ext h side) w
    | panel => exact forget x y w len

theorem one_left (side : x.side = y.side) :
    (menu lock).Test (waiting panel 0) x y ↔
      x.last = y.last ∧ (lock ≤ 0 → x.high = y.high) := by
  change (menu lock).At panel 1 x y ∧ (lock ≤ 0 → (menu lock).Reserve x y) ↔ _
  rw [idle_iff side]
  refine and_congr ?_ Iff.rfl
  constructor
  · intro h
    exact (Prod.mk.inj (h [false] rfl)).1
  · intro h w len
    obtain ⟨b,rfl⟩ := List.length_eq_one_iff.mp len
    exact Prod.ext h rfl

theorem two_left (side : x.side = y.side) :
    (menu lock).Test (waiting panel 1) x y ↔ (lock ≤ 1 → x.high = y.high) := by
  change (menu lock).At panel 2 x y ∧ (lock ≤ 1 → (menu lock).Reserve x y) ↔ _
  rw [idle_iff side]
  exact ⟨And.right, fun h => ⟨fun w len => forget x y w (Nat.le_of_eq len.symm), h⟩⟩

/-- Four tags exactly when the last commit is still cancellable, two otherwise. -/
abbrev Tags (lock : Nat) := { z : Bool × Bool // z.1 = true → lock ≤ 0 }

def label (lock : Nat) (p : Phase Request) (x : History) : Tags lock :=
  match p with
  | idle => ⟨(false,x.high), by simp⟩
  | waiting panel 0 => ⟨(decide (lock ≤ 0) && x.high,x.last), by simp; exact fun h _ => h⟩
  | waiting panel 1 => ⟨(false,decide (lock ≤ 1) && x.high), by simp⟩
  | _ => ⟨(false,false), by simp⟩

private theorem label_exact {p : Phase Request} (h : legal p) (side : x.side = y.side) :
    label lock p x = label lock p y ↔
      (menu lock).system.profile (p,x) = (menu lock).system.profile (p,y) := by
  rw [Menu.exact_profile, Subtype.ext_iff]
  cases p with
  | idle =>
    change _ ↔ (menu lock).Reserve x y
    rw [idle_iff side]
    simp [label]
  | done => simp [label, Menu.Test, Menu.compareAt]
  | waiting t n =>
    cases t with
    | score => exact False.elim h
    | panel =>
      change n ≤ 1 at h
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h with rfl | rfl
      · rw [one_left side]
        by_cases openNow : lock ≤ 0 <;> simp [label, openNow, and_comm]
      · rw [two_left side]
        by_cases openNow : lock ≤ 1 <;> simp [label, openNow]

/-- Four committed histories with the same side. The panel request
occurs just before the fourth verdict. -/
private def visit (a b c d : Bool) :=
  kick (kick (kick (kick ⟨false,false,false,false⟩ a) b) c) d

private def witness : Bool × Bool → History
  | (false,false) => visit false false false false
  | (false,true)  => visit true true true true
  | (true,false)  => visit true true false false
  | (true,true)   => visit true false false true

private theorem visits (a b c d : Bool) :
    (menu lock).system.Live (waiting panel 0, visit a b c d) := by
  have h : (menu lock).system.Live (menu lock).system.initial := .initial
  exact ((((h.next (commit a)).next (commit b)).next (commit c)).next
    (request panel)).next (commit d)

private theorem witness_live (z : Bool × Bool) :
    (menu lock).system.Live (waiting panel 0, witness z) := by
  rcases z with ⟨a,b⟩
  cases a <;> cases b <;> apply visits

private theorem witness_side (z : Bool × Bool) : (witness z).side = false := by
  rcases z with ⟨a,b⟩
  cases a <;> cases b <;> rfl

private theorem witness_tag (z : Tags lock) :
    label lock (waiting panel 0) (witness z.val) = z := by
  rcases z with ⟨⟨a,b⟩, h⟩
  apply Subtype.ext
  cases lock <;> cases a <;> cases b <;> simp_all [label, witness, visit, kick]

/-- A local table over any alphabet M exists precisely when M can name the
required tags. The upper bound covers any number of withdrawals and retries.
The lower bound uses just one public state and four real input histories. -/
theorem budget (lock : Nat) (M : Type) :
    (∃ tab : Table _ _ _ M, (menu lock).system.Correct tab (fun _ _ => True)) ↔
      ∃ f : Tags lock → M, ∀ a b, f a = f b → a = b := by
  rw [Model.exact_memory]
  constructor
  · rintro ⟨tag, ok⟩
    refine ⟨fun a => tag (waiting panel 0, witness a.val), fun a b eq => ?_⟩
    have side := (witness_side a.val).trans (witness_side b.val).symm
    have hp := ((ok _ (witness_live a.val)).2 _ (witness_live b.val)
      (Prod.ext rfl side)).mp eq
    have e := (label_exact (p := waiting panel 0) (by simp [legal]) side).mpr hp
    simpa only [witness_tag] using e
  · rintro ⟨f, inj⟩
    refine ⟨fun z => f (label lock z.1 z.2), ?_⟩
    rintro ⟨p,x⟩ hx
    refine ⟨trivial, ?_⟩
    rintro ⟨q,y⟩ _ same
    obtain ⟨rfl, side⟩ := Prod.mk.inj same
    have eq := label_exact (lock := lock) (x := x) (y := y)
      (reachable (u := menu lock) rfl rfl hx) side
    exact ⟨fun e => eq.mp (inj _ _ e), fun e => congrArg f (eq.mpr e)⟩

#koto_audit address
#koto_audit idle_iff
#koto_audit two_left
#koto_audit one_left
#koto_audit budget

end Keeper

/-! A relay has a fixed starting holder. Each challenger can take the
baton or leave it with its holder. The score shows the current holder.
The panel displays the next two challengers. -/
namespace Relay

structure Past (A : Type) where
  holder : A
  prev : A
  last : A

variable {A : Type} (seed : A) (lock : Nat)

def play (x : Past A) (e : A × Bool) : Past A :=
  ⟨if e.2 then e.1 else x.holder, x.last, e.1⟩

def menu : Menu (Past A) Unit (A × Bool) Request (A × A) where
  initial := ⟨seed,seed,seed⟩
  pc _ := ()
  advance := play
  visible := by intros; rfl
  read
    | score, x => (x.holder,x.holder)
    | panel, x => (x.prev,x.last)
  delay
    | score => 0
    | panel => 2
  locked _ := lock

private theorem forget (x y : Past A) : (menu seed lock).At panel 2 x y := by
  intro w len
  match w with
  | [_,_] => rfl
  | [] | [_] | _ :: _ :: _ :: _ => simp at len

private theorem reserve (x y : Past A) :
    (menu seed lock).Reserve x y ↔ x.holder = y.holder := by
  rw [Menu.reserve_at_deadlines]
  · constructor
    · intro h
      exact (Prod.mk.inj (h score [] rfl)).1
    · intro h t
      cases t with
      | score =>
        intro w len
        have empty : w = [] := List.eq_nil_of_length_eq_zero len
        subst w
        exact Prod.ext h h
      | panel => exact forget seed lock x y
  · intro t a b eq e
    cases t with
    | score =>
      have h : a.holder = b.holder := (Prod.mk.inj eq).1
      simp [menu, play, h]
    | panel => exact Prod.ext (Prod.mk.inj eq).2 rfl

private theorem last (x y : Past A) :
    (menu seed lock).Test (waiting panel 0) x y ↔
      x.last = y.last ∧ (lock ≤ 0 → x.holder = y.holder) := by
  change (menu seed lock).At panel 1 x y ∧
    (lock ≤ 0 → (menu seed lock).Reserve x y) ↔ _
  rw [reserve]
  refine and_congr ?_ Iff.rfl
  constructor
  · intro h
    exact (Prod.mk.inj (h [(seed,false)] rfl)).1
  · intro h w n
    obtain ⟨_,rfl⟩ := List.length_eq_one_iff.mp n
    exact Prod.ext h rfl

private def fields : Phase Request → Past A → A × A
  | idle, x => (seed,x.holder)
  | waiting panel 0, x => (x.holder,x.last)
  | waiting panel _, x => (seed,if lock ≤ 1 then x.holder else seed)
  | _, _ => (seed,seed)

private theorem fields_exact {p : Phase Request} (l : legal p) (x y : Past A) :
    (menu seed lock).Test p x y ↔
      (fields seed lock p x).2 = (fields seed lock p y).2 ∧
      (lock ≤ 0 → (fields seed lock p x).1 = (fields seed lock p y).1) := by
  cases p with
  | idle => simp [Menu.Test, Menu.compareAt, fields, reserve]
  | done => simp [Menu.Test, Menu.compareAt, fields]
  | waiting t n =>
    cases t with
    | score => exact False.elim l
    | panel =>
      change n ≤ 1 at l
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp l with rfl | rfl
      · exact last seed lock x y
      · change (menu seed lock).At panel 2 x y ∧
          (lock ≤ 1 → (menu seed lock).Reserve x y) ↔ _
        by_cases c : lock ≤ 1 <;> simp [forget, reserve, fields, c]

private theorem arrived (a b : A) :
    (menu seed lock).system.Live (waiting panel 0, ⟨a,a,b⟩) := by
  have h : (menu seed lock).system.Live (menu seed lock).system.initial := .initial
  exact ((h.next (commit (a,true))).next (request panel)).next (commit (b,false))

/-- Closing cancellation by the last challenge needs one name per player.
Keeping it open needs one name per ordered pair of holder and challenger.
This equivalence includes all deterministic tables and unrestricted play. -/
theorem capacity (M : Type) :
    (∃ tab : Table _ _ _ M, (menu seed lock).system.Correct tab (fun _ _ => True)) ↔
    ∃ enc : A → A → M, ∀ a b c d, enc a b = enc c d ↔
      b = d ∧ (lock ≤ 0 → a = c) := by
  rw [Model.exact_memory]
  constructor
  · rintro ⟨tag, ok⟩
    refine ⟨fun a b => tag (waiting panel 0, ⟨a,a,b⟩), fun a b c d => ?_⟩
    exact ((ok _ (arrived seed lock a b)).2 _ (arrived seed lock c d) rfl).trans
      (Menu.exact_profile.trans (last seed lock _ _))
  · rintro ⟨enc, name⟩
    refine ⟨fun z => Function.uncurry enc (fields seed lock z.1 z.2), ?_⟩
    rintro ⟨p,x⟩ hx
    refine ⟨trivial, ?_⟩
    rintro ⟨q,y⟩ _ eq
    obtain ⟨rfl, _⟩ := Prod.mk.inj eq
    have l : legal p := reachable (u := menu seed lock) rfl rfl hx
    exact (name _ _ _ _).trans (Menu.exact_profile.trans (fields_exact seed lock l x y)).symm

#koto_audit capacity
end Relay
end Koto.Role.Notice
