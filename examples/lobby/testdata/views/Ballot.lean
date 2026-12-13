import Producers

/-! A table has two players and exchanges a vote and a verdict with
the referee. Internal role numbers are dense. A manifest supplies
the stable external names. -/
namespace Koto.Regions.Ballot
open Link Link.Buffered Producers
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

structure Config where
  count : Nat
  reads : List Nat
  referee : Endpoint
  answer : Roster → Bool

open Config

def tables (c : Config) := (List.range (count c)).map (·+1)

def owner (c : Config) (i : Nat) := (i-count c-1)/2+1
def readyAt (c : Config) (x : Roster) (i : Nat) :=
  (x (owner c i)).val.testBit ((i-count c-1)%2)

def game (c : Config) (x : Roster) : Room (3*count c+1) :=
  ⟨fun i =>
    if i.val = 0 then referee c
    else if i.val ≤ count c then tableAt (count c+2*i.val-1)
    else player (readyAt c x i) (owner c i),Buffered.empty⟩

def returned (b : Bool) : Endpoint := ⟨.pure (.bool b),⟨[],none⟩,[]⟩

def finalRoom (c : Config) (x : Roster) : Room (3*count c+1) :=
  ⟨fun _ => returned (answer c x),Buffered.empty⟩

def outline (c : Config) : List Turn :=
  let v := Sequence.Value.bool false
  let finish := fun i => [Turn.localAction i, .localAction i]
  let ps := (List.range (2*count c)).map (· + (count c+1))
  ps.map (fun i => Turn.send i (owner c i) v) ++
    (tables c).flatMap (fun t =>
      let i := count c+2*t-1
      [.recv i t v, .recv (i+1) t v, .send t 0 v]) ++
    (reads c).map (fun i => Turn.recv i 0 v) ++
    (tables c).map (fun i => Turn.send 0 i v) ++ finish 0 ++
    (tables c).flatMap (fun t =>
      let i := count c+2*t-1
      [.recv 0 t v, .send t i v, .send t (i+1) v] ++ finish t) ++
    ps.flatMap fun i => .recv (owner c i) i v :: finish i

def words (c : Config) (x : Roster) : Support.Words :=
  Support.labeled (outline c) fun (i,j) _ => .bool
    (if count c < i then readyAt c x i else if j = 0 then vote i (x i) else answer c x)

def atTable (t i : Nat) (p : Pairing) (b : Bool) : List Port :=
  [.recv i (.bool (p.val.testBit 0)), .recv (i+1) (.bool (p.val.testBit 1)),
   .send 0 (.bool (vote t p)), .recv 0 (.bool b), .send i (.bool b), .send (i+1) (.bool b),
   .localAction, .localAction]

def atPlayer (t : Nat) (a b : Bool) : List Port :=
  [.send t (.bool a),.recv t (.bool b),.localAction,.localAction]

def stream (c : Config) (x : Roster) := (reads c).map fun i => (i,vote i (x i))

def atRef (c : Config) (xs : List (Nat × Bool)) (b : Bool) : List Port :=
  xs.map (fun (i,a) => Port.recv i (.bool a)) ++
    (tables c).map (fun i => .send i (.bool b)) ++ [.localAction,.localAction]

def ports (c : Config) (x : Roster) (i : Nat) :=
  if i = 0 then atRef c (stream c x) (answer c x)
  else if i ≤ count c then atTable i (count c+2*i-1) (x i) (answer c x)
  else atPlayer (owner c i) (readyAt c x i) (answer c x)

def Feasible (c : Config) : Prop :=
  (outline c).all (Turn.legal (3*count c+1)) = true ∧
    ((drain one Buffered.empty (outline c)).map fun q => drained q (outline c)) = some true

instance (c : Config) : Decidable (Feasible c) := by unfold Feasible; infer_instance

def Projects (c : Config) (x : Roster) : Prop :=
  (List.finRange (3*count c+1)).map (fun i : Fin (3*count c+1) => words c x i) =
    (List.finRange (3*count c+1)).map (fun i : Fin (3*count c+1) => ports c x i)

theorem projections {c : Config} {x : Roster} (eq : Projects c x) (i : Fin (3*count c+1)) :
    words c x i = ports c x i := List.map_inj_left.mp eq i (List.mem_finRange i)

def Replies (c : Config) (x : Roster) : Prop :=
  replayPorts (referee c) (atRef c (stream c x) (answer c x)) = some (returned (answer c x))

private theorem checks (c : Config) (x : Roster)
    (lo : 3 ≤ count c) (bound : count c ≤ 6) (ref : Replies c x) (i : Fin (3*count c+1)) :
    replayPorts ((game c x).roles i) (ports c x i) = some (returned (answer c x)) := by
  simp only [ports,game]
  split
  · exact ref
  split
  · have tableOK : ∀ (n : Fin 4) (t : Fin 6) (p : Fin 4) (b : Bool),
        let j := n.val+3+2*(t.val+1)-1
        replayPorts (tableAt j) (atTable (t.val+1) j p b) = some (returned b) := by decide
    have ok := tableOK ⟨count c-3,by omega⟩ ⟨i.val-1,by omega⟩ (x i) (answer c x)
    simpa only [show count c - 3 + 3 = count c by omega,show i.val-1+1 = i.val by omega] using ok
  · have playerOK : ∀ (t : Fin 7) (a b : Bool),
        replayPorts (player a t) (atPlayer t a b) = some (returned b) := by decide
    exact playerOK ⟨owner c i,by unfold owner; omega⟩ _ _

theorem realizes {c : Config} {x : Roster} (lo : 3 ≤ count c) (bound : count c ≤ 6)
    (ok : Feasible c) (eq : Projects c x) (ref : Replies c x) :
    Support.Realizes one (game c x) (finalRoom c x) (words c x) := by
  obtain ⟨legal,clear⟩ := ok
  obtain ⟨q,wire,done⟩ := Option.map_eq_some_iff.mp clear
  have empty := wire.trans (congrArg some (checked_empty wire done))
  refine Support.labeled_run _ legal empty ?_
  intro i
  change replayPorts ((game c x).roles i) (words c x i) = some (returned (answer c x))
  rw [projections eq]
  exact checks c x lo bound ref i

#koto_audit realizes

def see : Port → Option (Nat × Bool)
  | .recv t (.bool b) => some (t,b)
  | _ => none

def manifest (source : String) (tables reads : List Nat) : Lean.Json :=
  let tbl := fun t => "table" ++ toString (t : Nat)
  let pl := fun i => "player" ++ toString (i : Nat)
  let role := fun (id src : String) (peers : List (Option String)) =>
    Lean.Json.mkObj [("name",.str id),("source",.str (src ++ "/role.kir")),
      ("peers",Lean.toJson peers)]
  let ref := role "referee" source
    ((reads ++ tables).map fun t => some (tbl t))
  let ts := tables.map fun t =>
    let a := some (pl (2*t-1))
    let b := some (pl (2*t))
    role (tbl t) "table" [a,b,none,none,a,b]
  let ps := tables.flatMap fun t =>
    [role (pl (2*t-1)) "ready" [none,none],role (pl (2*t)) "ready" [none,none]]
  Lean.Json.mkObj [("format",.str "koto/link/1"),("roles",Lean.toJson (ref :: ts ++ ps))]

end Koto.Regions.Ballot
