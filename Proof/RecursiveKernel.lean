import Proof.RecursiveObservation
import Proof.KernelAdequacy

/-! Observation of the independent evaluator. A silent instruction costs
    zero in this experiment. The runner still checks its own clock on
    resume and the owner still validates each event. -/
namespace Koto.Kernel.Relational
open RecursiveRelation

variable {V U W B : Type} {P : Program V} {Q : Program U}
  {g : Gate V W} {f : Gate U W} {R : V → U → Prop}

structure Command (R : V → U → Prop) (W : Type) where
  left : Label V W
  right : Label U W
  pair : Labels R left right

def Command.charge (c : Command R W) :=
  match c.left with
  | .silent => 0
  | .save | .io _ | .resume .. => 1

def experiment (R : V → U → Prop) (P : Program V) (Q : Program U)
    (g : Gate V W) (f : Gate U W) (loans : Lifetime.Loans)
    (l : V → B) (r : U → B) :
    Test (Node V W) (Node U W) (Command R W) (Observation B × Clock W × Installed.Host) :=
  ⟨read P l,read Q r,fun x c => advance P g loans x c.left,
   fun y c => advance Q f loans y c.right,Command.charge⟩

variable {loans : Lifetime.Loans} {l : V → B} {r : U → B}
  {x : Node V W} {y : Node U W}

local notation "T" => experiment R P Q g f loans l r

theorem Nodes.bounded (env : Programs R P Q) (gates : Gates R g f)
    (view : ∀ a b, R a b → l a = r b) (start : Nodes R x y)
    (n : Nat) (loans : Lifetime.Loans) :
    (experiment R P Q g f loans l r).related (n,some x,some y) := by
  let inv : Test.Query (Node V W) (Node U W) → Prop := fun q => Match (Nodes R) q.2.1 q.2.2
  have adm : Admits (Test.budget _ _) inv := by
    refine ⟨fun _ _ => trivial,?_⟩
    intro q p e pair
    unfold inv
    rw [e.2]
    exact pair
  refine coinduction adm ?_ _ (.both start)
  rintro ⟨i,a,b⟩ (h : Match (Nodes R) a b)
  cases h with
  | none => exact ⟨rfl,fun h => by contradiction⟩
  | both rel =>
    exact ⟨congrArg some (rel.read_eq env view),
      fun _ c _ => step (loans := loans) env gates rel c.pair⟩

theorem run_experiment (cs : List (Command R W)) (a : Option (Node V W))
    (b : Option (Node U W)) :
    (T).run (a,b) cs =
      (a.bind fun z => execute P g loans z (cs.map Command.left),
       b.bind fun z => execute Q f loans z (cs.map Command.right)) := by
  induction cs generalizing a b with
  | nil => cases a <;> cases b <;> rfl
  | cons c cs ih =>
    change (T).run ((T).move (a,b) c) cs = _
    rw [Test.move,ih]
    cases a <;> cases b <;> simp [experiment,execute]

/-- Exact for arbitrary pairs of evaluator states. No syntactic relation
    between the two programs, validity of either state or fairness is needed. -/
theorem bounded_iff (n : Nat) :
    (T).related (n,some x,some y) ↔
    ∀ cs : List (Command R W), (T).price cs ≤ n →
      (execute P g loans x (cs.map Command.left)).map (read P l) =
      (execute Q f loans y (cs.map Command.right)).map (read Q r) := by
  rw [Test.exact]
  unfold Test.passes
  simp only [Test.now,run_experiment,Option.bind_some]
  rfl

def spin (clock : Clock W) (host : Installed.Host) : Node V W :=
  ⟨.active (.eval (.app RecursiveFunctions.loop .unit)),clock,host⟩

theorem silent_loop (clock : Clock W) (host : Installed.Host) :
    advance P g loans (spin clock host) .silent = some (spin clock host) := by
  have tick : Step P (.eval (.app RecursiveFunctions.loop .unit))
      (.eval (.app RecursiveFunctions.loop .unit)) :=
    .eval (RecursiveFunctions.loop_unfold .unit)
  simp [spin,advance,tick.inspect]

private theorem same_labels {a b : Label V W} (ok : Labels Eq a b) : a = b := by
  cases ok with
  | resume h => cases h; rfl
  | _ => rfl

/-- A live evaluator state, with no failing command on the exhibited cycle.
    The two stable fixed points disagree even with equal clocks and owners. -/
theorem loop_separates (P : Program V) (g : Gate V W) (loans : Lifetime.Loans)
    (l : V → B) (clock : Clock W) (host : Installed.Host) (n : Nat) :
    let t := experiment Eq P P g g loans l l
    let q := (n,some (spin clock host),some (spin clock host))
    t.related q ∧ ¬ t.finite q := by
  intro t q
  constructor
  · apply (bounded_iff _).mpr
    intro cs _
    have heads : cs.map Command.left = cs.map Command.right := by
      exact List.map_congr_left fun c _ => same_labels c.pair
    rw [heads]
  · intro h
    let c : Command (@Eq V) W := ⟨.silent,.silent,.silent⟩
    have self : t.asks q q := by
      refine ⟨rfl,c,Nat.zero_le _,?_⟩
      simp [q,t,c,Command.charge,experiment,Test.move,silent_loop]
    have noSelf (z) (a : Acc t.asks z) : ¬ t.asks z z := by
      induction a with
      | intro i _ ih => exact fun loop => ih i loop loop
    exact noSelf q h.2 self

end Koto.Kernel.Relational
