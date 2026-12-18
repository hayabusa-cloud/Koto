import Lineup
import Schedule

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

-- A reservation is made separately at every command. The deployment
-- limits their sum while all commands are installed at once.
def charge (i : Nat) : Nat := (Native.Capacity.config (Native.rows i plan) ports.length).2.2.2

theorem perRole : charge 0 = 4 ∧ charge 1 = 6 ∧ ∀ v : Rank, charge (2+v.val) = 2 := by
  decide +kernel

def group : Tree → Nat
  | .leaf v => charge (2+v.val)
  | .join a b => charge 1 + group a + group b

private theorem subtree (t : Tree) : group t + 6 = 8 * t.seats.length := by
  induction t with
  | leaf v => simp [group,Tree.seats,perRole.2.2 v]
  | join a b l r =>
    simp only [group,Tree.seats,List.length_append,perRole.2.1]
    omega

def reserve (l r : Layout) := charge 0 + group l.game + group r.game

theorem reservation (l r : Layout) :
    reserve l r = slots (Layout.fork l r).roster.length := by
  have left := subtree l.game
  have right := subtree r.game
  rw [sameOrder,List.length_map] at left right
  simp only [reserve,perRole.1,slots,Layout.roster,List.length_append]
  omega

/-- Both budgets and all answers concern the very same deployed shape. -/
theorem admission {xs : List Seat} (seats : 2 ≤ xs.length) (due limit : Nat) :
    pack xs ≤ 2^due ∧ slots xs.length ≤ limit ↔
      ∃ l r, choose xs = some (.fork l r) ∧ (Layout.fork l r).cost ≤ due ∧
        reserve l r ≤ limit ∧ ∀ replies, Final l.game r.game replies ↔
          replies = answers (winner (xs.map Prod.fst)) (Layout.fork l r).game := by
  have ne : xs ≠ [] := by intro e; simp [e] at seats
  rw [← feasible ne]
  constructor
  · rintro ⟨⟨t,h,fast⟩,room⟩
    cases t with
    | leaf s =>
      have order := (minimum h).1
      simp [← order, Layout.roster] at seats
    | fork l r =>
      rw [← (minimum h).1,← reservation] at room
      exact ⟨l,r,h,fast,room,fun replies => (result h replies).2⟩
  · rintro ⟨l,r,h,fast,room,_⟩
    rw [reservation,(minimum h).1] at room
    exact ⟨⟨_,h,fast⟩,room⟩

end Schedule

#print axioms Schedule.reservation
#print axioms Schedule.admission
#print axioms Schedule.result
#print axioms mates
#print axioms order
#print axioms contract
#print axioms final_iff
#print axioms observable
end Koto.Port.Tournament
