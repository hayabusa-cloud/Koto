import Lineup
import Placement

namespace Koto.Port.Tournament

abbrev Rank := Fin 3

abbrev Edge := Nat × Nat
abbrev Message := Bool × String × Nat

def boundary (e : Edge) : List Message :=
  (Native.rows e.1 plan).filterMap fun
    | (.recv tag n _, some j) => if j = e.2 then some (false,tag,n) else none
    | (.send tag n .., some j) => if j = e.2 then some (true,tag,n) else none
    | _ => none

def sockets : List Edge := [(0,1),(0,2),(1,3),(1,4)]
def plugs : List Edge := [(1,0),(2,0),(3,1),(4,1)]

/-- A parent can attach any subtree to either child position. Compare
    both schema fingerprints as well as arity and direction. -/
theorem mates (x y : Edge) (hx : x ∈ sockets) (hy : y ∈ plugs) :
    ∃ b a, boundary x = [(false,b,3),(true,a,3)] ∧
      boundary y = [(true,b,3),(false,a,3)] := by
  let b := ((boundary (0,1))[0]!).2.1
  let a := ((boundary (0,1))[1]!).2.1
  have parent : sockets.all (fun s => boundary s == [(false,b,3),(true,a,3)]) := by
    unfold a b
    decide +kernel
  have child : plugs.all (fun s => boundary s == [(true,b,3),(false,a,3)]) := by
    unfold a b
    decide +kernel
  exact ⟨b,a,eq_of_beq (List.all_eq_true.mp parent x hx),eq_of_beq (List.all_eq_true.mp child y hy)⟩

theorem order : declared = [[1,2,1,2],[3,4,0,0,3,4],[0,0],[1,1],[1,1]] := by decide

def pick (x y : Rank) : Rank := if x = 0 then y else x

def executeRole (p : Interface) (ranks : List (Option Nat)) : Option Nat := do
  let events := ranks.map fun r => Event.poll 0 true r
  let c ← run (fun _ => []) (start p) events
  let [.ret n w] := c.rest | none
  guard c.held.isEmpty
  let result := w.eval c.data
  guard (result < n)
  return result

def seat (v : Rank) : Interface :=
  if v = 0 then Role2.endpoint else if v = 1 then Role3.endpoint else Role4.endpoint

def player (v up down : Rank) :=
  executeRole (seat v) [some up.val, some down.val, none]

def relay (a b up down left right : Rank) :=
  executeRole Role1.endpoint
    [some a.val, some b.val, some up.val, some down.val, some left.val, some right.val, none]

def table (a b left right : Rank) :=
  executeRole Role0.endpoint [some a.val, some b.val, none, some left.val, some right.val, none, none]

-- The three laws are calculated from the linked source programs. Each
-- argument ranges over the whole wire type, including wrong proposals.
theorem player_law : ∀ v u d : Rank, player v u d =
    if u = v then some d.val else none := by decide +kernel

theorem relay_law : ∀ a b u d l r : Rank, relay a b u d l r =
    if u = pick a b ∧ l = d ∧ r = d then some d.val else none := by decide +kernel

theorem table_law : ∀ a b l r : Rank, table a b l r =
    if l = pick a b ∧ r = pick a b then some (pick a b).val else none := by decide +kernel

inductive Tree where
  | leaf (bid : Rank)
  | join (l r : Tree)

def Tree.seats : Tree → List Rank
  | .leaf b => [b]
  | .join x y => x.seats ++ y.seats

def winner (xs : List Rank) := xs.foldr pick 0

private theorem assoc : ∀ a b c : Rank, pick a (pick b c) = pick (pick a b) c := by decide
private theorem single : ∀ v : Rank, winner [v] = v := by decide

theorem append (xs ys : List Rank) : winner (xs ++ ys) = pick (winner xs) (winner ys) := by
  induction xs with
  | nil => simp [winner,pick]
  | cons x xs ih =>
    change pick x (winner (xs ++ ys)) = pick (pick x (winner xs)) (winner ys)
    rw [ih,assoc]

/-- One up and one down rank per edge. Each occurrence binds its local
    child names independently. Answers list every node's actual return. -/
inductive Plays : Tree → Rank → Rank → List Rank → Prop where
  | leaf {v u d result : Rank} (ok : player v u d = some result.val) :
    Plays (.leaf v) u d [result]
  | join {x y u d a b l r xs ys} {result : Rank}
    (left : Plays x a l xs) (right : Plays y b r ys)
    (ok : relay a b u d l r = some result.val) :
    Plays (.join x y) u d (result :: (xs ++ ys))

def answers (d : Rank) : Tree → List Rank
  | .leaf _ => [d]
  | .join x y => d :: (answers d x ++ answers d y)

theorem contract (t : Tree) (u d : Rank) (rs : List Rank) :
    Plays t u d rs ↔ u = winner t.seats ∧ rs = answers d t := by
  constructor
  · intro h
    induction h with
    | leaf ok =>
      rw [player_law] at ok
      split at ok
      · rename_i h
        exact ⟨h.trans (single _).symm,congrArg (fun v => [v]) (Fin.ext (Option.some.inj ok)).symm⟩
      · contradiction
    | join _ _ ok ihx ihy =>
      rw [relay_law] at ok
      split at ok
      · rename_i h
        obtain ⟨rfl,rfl,rfl⟩ := h
        have := Fin.ext (Option.some.inj ok)
        simp [Tree.seats,append,answers,ihx,ihy,this]
      · contradiction
  · rintro ⟨rfl,rfl⟩
    induction t with
    | leaf v =>
      apply Plays.leaf
      rw [player_law]
      simp [Tree.seats,single]
    | join x y hx hy =>
      apply Plays.join hx hy
      simp [relay_law,Tree.seats,append]

def Final (x y : Tree) (rs : List Rank) : Prop :=
  ∃ a b l r xs ys, ∃ v : Rank, Plays x a l xs ∧ Plays y b r ys ∧
    table a b l r = some v.val ∧ rs = v :: (xs ++ ys)

/-- Every bracketing of the same seats admits precisely one complete
    vector of replies. Neither parent needs to know either child's shape. -/
theorem final_iff (x y : Tree) (rs : List Rank) :
    Final x y rs ↔ rs = answers (winner (x.seats ++ y.seats)) (.join x y) := by
  simp only [Final,contract,table_law,append,answers]
  constructor
  · rintro ⟨_,_,l,r,_,_,v,⟨rfl,rfl⟩,⟨rfl,rfl⟩,ok,rfl⟩
    split at ok
    · rename_i h
      rw [h.1,h.2,Fin.ext (Option.some.inj ok)]
    · contradiction
  · intro eq
    let d := pick (winner x.seats) (winner y.seats)
    exact ⟨_,_,d,d,_,_,d,⟨rfl,rfl⟩,⟨rfl,rfl⟩,ite_eq_left ⟨rfl,rfl⟩,eq⟩

theorem observable (x y : Tree) :
    winner x.seats = winner y.seats ↔
      ∀ before after, winner (before ++ (x.seats ++ after)) =
        winner (before ++ (y.seats ++ after)) := by
  constructor
  · intro eq before after
    rw [append,append before,append x.seats,append y.seats,eq]
  · intro eq
    simpa using eq [] []

namespace Schedule

def Layout.game : Layout → Tree
  | .leaf s => .leaf s.1
  | .fork x y => .join x.game y.game

theorem sameOrder (t : Layout) : t.game.seats = t.roster.map Prod.fst := by
  induction t with
  | leaf => rfl
  | fork _ _ a b => simp [Layout.game,Tree.seats,Layout.roster,a,b]

/-- The very tree selected by the planner is optimal for the supplied
    readiness bounds and has the same completed answers as the roster. -/
theorem result {xs l r} (h : choose xs = some (.fork l r)) (replies : List Rank) :
    (∀ u : Layout, u.roster = xs → (Layout.fork l r).cost ≤ u.cost) ∧
    (Final l.game r.game replies ↔
      replies = answers (winner (xs.map Prod.fst)) (Layout.fork l r).game) := by
  obtain ⟨order,fast⟩ := minimum h
  refine ⟨fast,?_⟩
  rw [← order, ← sameOrder]
  exact final_iff l.game r.game replies

open Native.Policy (Budget budget)

-- Read both counts from the linked roles. Even a send-only or
-- receive-only connection reserves input and control capacity.
def counts (i : Nat) : Nat × Nat :=
  let cfg := Native.Capacity.config (Native.rows i plan) ports.length
  (cfg.1.length,cfg.2.2.2)

theorem perRole :
    counts 0 = (2,4) ∧ counts 1 = (3,6) ∧ ∀ v : Rank, counts (2+v.val) = (1,2) := by
  decide +kernel

def plus (a b : Budget) : Budget :=
  ⟨a.ordinary + b.ordinary, a.control + b.control, a.bytes + b.bytes, a.blocks + b.blocks,
   a.records + b.records, a.spans + b.spans, a.requests + b.requests,
   a.controlRequests + b.controlRequests, a.receipts + b.receipts, a.waiters + b.waiters⟩

theorem compose (f : Bool) (i a j b : Nat) :
    plus (budget f i a) (budget f j b) = budget f (i+j) (a+b) := by
  cases f <;> simp [plus,budget,Native.Policy.charge] <;> omega

def role (f : Bool) (i : Nat) := budget f (counts i).1 (counts i).2

def group (f : Bool) : Tree → Budget
  | .leaf v => role f (2+v.val)
  | .join a b => plus (role f 1) (plus (group f a) (group f b))

private theorem subtree (f : Bool) (t : Tree) :
    0 < t.seats.length ∧
      group f t = budget f (4*t.seats.length-3) (8*t.seats.length-6) := by
  induction t with
  | leaf v => simp [group,role,Tree.seats,perRole.2.2 v]
  | join a b l r =>
    simp only [group,role,Tree.seats,List.length_append,perRole.2.1,l.2,r.2,compose]
    refine ⟨by omega,?_⟩
    congr 1 <;> omega

def reserve (f : Bool) (l r : Layout) := plus (role f 0) (plus (group f l.game) (group f r.game))

theorem reservation (f : Bool) (l r : Layout) :
    reserve f l r = required f (Layout.fork l r).roster.length := by
  have left := subtree f l.game
  have right := subtree f r.game
  rw [sameOrder,List.length_map] at left right
  simp only [reserve,role,perRole.1,required,Layout.roster,List.length_append,left.2,right.2,compose]
  congr 1 <;> omega

/-- The deadline, all resource limits and the answers concern the same tree. -/
theorem admission {xs : List Seat} (seats : 2 ≤ xs.length) (f : Bool) (due : Nat) (room : Budget) :
    pack xs ≤ 2^due ∧ (required f xs.length).Fits room ↔
      ∃ l r, choose xs = some (.fork l r) ∧ (Layout.fork l r).cost ≤ due ∧
        (reserve f l r).Fits room ∧ ∀ replies, Final l.game r.game replies ↔
          replies = answers (winner (xs.map Prod.fst)) (Layout.fork l r).game := by
  have ne : xs ≠ [] := by intro e; simp [e] at seats
  rw [← feasible ne]
  constructor
  · rintro ⟨⟨t,h,fast⟩,fits⟩
    cases t with
    | leaf s =>
      have order := (minimum h).1
      simp [← order, Layout.roster] at seats
    | fork l r =>
      rw [← (minimum h).1,← reservation] at fits
      exact ⟨l,r,h,fast,fits,fun replies => (result h replies).2⟩
  · rintro ⟨l,r,h,fast,fits,_⟩
    rw [reservation,(minimum h).1] at fits
    exact ⟨⟨_,h,fast⟩,fits⟩

-- The allocation counts whole commands. Sum their actual linked
-- policies at each host, including players with different bids.
def copies (b : Budget) : Nat → Budget
  | 0 => budget false 0 0
  | n+1 => plus b (copies b n)

private theorem repeated (f : Bool) (d n : Nat) :
    copies (budget f d (2*d)) n = budget f (d*n) (2*(d*n)) := by
  induction n with
  | zero => cases f <;> rfl
  | succ n ih =>
    rw [copies, ih, compose, Nat.mul_succ]
    congr 1 <;> omega

def playerCosts (f : Bool) : List Rank → Budget
  | [] => budget false 0 0
  | v :: vs => plus (role f (2+v.val)) (playerCosts f vs)

theorem installed (f : Bool) (vs : List Rank) (t r : Nat) :
    let d := (Jobs.mk vs.length t r).units
    plus (playerCosts f vs) (plus (copies (role f 0) t) (copies (role f 1) r)) =
      budget f d (2*d) := by
  have players : playerCosts f vs = budget f vs.length (2*vs.length) := by
    induction vs with
    | nil => cases f <;> rfl
    | cons v vs ih =>
      simp only [playerCosts,role,perRole.2.2 v,ih,compose,List.length_cons]
      congr 1 <;> omega
  rw [players, role, perRole.1, role, perRole.2.1]
  rw [show 4 = 2*2 from rfl, show 6 = 2*3 from rfl, repeated, repeated, compose, compose]
  simp only [Jobs.units]
  congr 1 <;> omega

def relays : Tree → Nat
  | .leaf _ => 0
  | .join a b => 1 + relays a + relays b

private theorem size (t : Tree) : relays t + 1 = t.seats.length := by
  induction t with
  | leaf => rfl
  | join a b l r => simp only [relays, Tree.seats, List.length_append]; omega

/-- The same ordered tree meets the deadline, fits the separate hosts
    and returns the winner. A failed placement rules out every grouping
    in this model because each has exactly the same role counts. -/
theorem deployment {xs : List Seat} (seats : 2 ≤ xs.length) (f : Bool) (due : Nat) (bs : List Budget) :
    pack xs ≤ 2^due ∧ (∃ jobs, Fits f bs xs.length 1 (xs.length-2) jobs) ↔
      ∃ l r jobs, choose xs = some (.fork l r) ∧ (Layout.fork l r).cost ≤ due ∧
        place f bs xs.length = some jobs ∧
        Fits f bs (Layout.fork l r).game.seats.length 1 (relays l.game + relays r.game) jobs ∧
        ∀ replies, Final l.game r.game replies ↔
          replies = answers (winner (xs.map Prod.fst)) (Layout.fork l r).game := by
  have ne : xs ≠ [] := by intro e; simp [e] at seats
  rw [← feasible ne, ← place_iff]
  constructor
  · rintro ⟨⟨t,h,fast⟩,jobs,fit⟩
    cases t with
    | leaf s =>
      have order := (minimum h).1
      simp [← order, Layout.roster] at seats
    | fork l r =>
      refine ⟨l,r,jobs,h,fast,fit,?_,fun replies => (result h replies).2⟩
      have n : (Layout.fork l r).game.seats.length = xs.length := by
        rw [sameOrder, List.length_map, (minimum h).1]
      rw [n]
      simp only [Layout.game, Tree.seats, List.length_append] at n
      have left := size l.game
      have right := size r.game
      rw [show relays l.game + relays r.game = xs.length-2 by omega]
      exact placed fit
  · rintro ⟨l,r,jobs,h,fast,fit,_⟩
    exact ⟨⟨_,h,fast⟩,jobs,fit⟩

end Schedule

#print axioms Schedule.installed
#print axioms Schedule.deployment

#print axioms Schedule.compose
#print axioms Schedule.reservation
#print axioms Schedule.admission
#print axioms Schedule.result
#print axioms mates
#print axioms order
#print axioms contract
#print axioms final_iff
#print axioms observable
end Koto.Port.Tournament
