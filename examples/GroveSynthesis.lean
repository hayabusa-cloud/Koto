import GroveWidth
import FacetSynthesis

namespace Koto.Grove
open Braid

variable {X Y U D Z T A B C F Q J : Type} {n : Nat}

/-- The test and construction are separate so rejected alternatives need no code. -/
structure Solver (p : Port X Y U D) where
  inputs : Cover X
  test : {Q : Type} → Cover Q → (Q → X → Y) → Bool
  build : {Q : Type} → Cover Q → (Q → X → Y) → Plan p Q
  correct : ∀ {Q : Type} (q : Cover Q) g, test q g = true ↔ Can p g
  works : ∀ {Q : Type} (q : Cover Q) g, Can p g → Works g (build q g)

def every (c : Cover X) (p : X → Bool) := c.items.all p

theorem everyIff {c : Cover X} {p : X → Bool} :
    every c p = true ↔ ∀ x, p x = true :=
  List.all_eq_true.trans ⟨fun w x => w x (c.full x),fun h x _ => h x⟩

def within [DecidableEq U] [DecidableEq Y] (x : Cover X) (b : Cover U)
    (a : X → U) (n : Nat) (q : Cover Q) (g : Q → X → Y) :=
  every b fun u => decide ((palette x q a g u).length ≤ n)

theorem withinIff [DecidableEq U] [DecidableEq Y] [NeZero n] {x : Cover X}
    {b : Cover U} {a : X → U} {q : Cover Q} {g : Q → X → Y} :
    within x b a n q g = true ↔ Capacity a g (Fin n) := by
  simp only [within,everyIff,decide_eq_true_eq,width x q,Fits]

theorem labelOK [DecidableEq U] [DecidableEq Y] [NeZero n] (x : Cover X) (q : Cover Q)
    {a : X → U} {g : Q → X → Y} (h : Capacity a g (Fin n)) :
    Enough a g (label x q a g n) :=
  (rowLaw x a g).mpr fun _ _ _ eq => (labelExact x q a g (lower x q a g h)).mp eq

def base [DecidableEq X] [DecidableEq U] (x : Cover X) (b : Cover U)
    (a : X → U) (Y : Type) [DecidableEq Y] [Inhabited Y] (n : Nat) [NeZero n] :
    Solver (leaf a Y (Fin n)) where
  inputs := x
  test q g := within x b a n q g
  build q g :=
    let e := label x q a g n
    terminal a g e (locate (cross q x) (fun i => (i.2,e (a i.2) i.1))) default
  correct _ _ := withinIff.trans leafLaw.symm
  works q _ h := terminalOK (labelOK x q (leafLaw.mp h)) (locateOK _ _)

variable [DecidableEq A] [DecidableEq C] [DecidableEq Y] [DecidableEq T]
  {l : Port X Y A B} {r : Port Z T C F}

def compatible (x : Cover X) (z : Cover Z) (a : X → A) (c : Z → C)
    (q : Cover Q) (h : Q → X × Z → Y × T) :=
  every q fun i => every x fun j => every z fun k =>
    (every z fun w => decide (c k = c w → (h i (j,k)).1 = (h i (j,w)).1)) &&
    (every x fun v => decide (a j = a v → (h i (j,k)).2 = (h i (v,k)).2))

theorem compatibleIff {x : Cover X} {z : Cover Z} {a : X → A} {c : Z → C}
    {q : Cover Q} {h : Q → X × Z → Y × T} :
    compatible x z a c q h = true ↔ Cross a c h := by
  simp only [compatible,everyIff,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨fun w => ⟨fun i j k => (w i j k).1,fun i k j => (w i j k).2⟩,
    fun w i j k => ⟨w.1 i j k,w.2 i k j⟩⟩

def branch [DecidableEq U] [Inhabited B] [Inhabited F] (s : Solver l) (t : Solver r)
    (u : A → C → U) (b : Cover U) (n : Nat) [NeZero n] :
    Solver (join l r u (Fin n)) where
  inputs := cross s.inputs t.inputs
  test q h :=
    compatible s.inputs t.inputs l.ask r.ask q h &&
    (within (cross s.inputs t.inputs) b (join l r u (Fin n)).ask n q h &&
    (s.test (cross q t.inputs) (west h) && t.test (cross q s.inputs) (east h)))
  build q h :=
    let x := cross s.inputs t.inputs
    let e := label x q (join l r u (Fin n)).ask h n
    link u e (s.build (cross q t.inputs) (west h)) (t.build (cross q s.inputs) (east h))
      (locate (cross q x) (key l r u e)) default
  correct _ _ := by
    simp only [Bool.and_eq_true, compatibleIff, withinIff, s.correct, t.correct]
    exact (and_left_comm).trans cut.symm
  works q h w := by
    obtain ⟨a,c,i,j⟩ := cut.mp w
    exact linkOK (labelOK _ _ a) c (s.works _ _ i) (t.works _ _ j) (locateOK _ _)

/-- The candidate index can choose a tree, boundary types, input permutation,
placement and price. All alternatives face the same participant requests. -/
structure Offer (Q : Type) where
  Input : Type
  Output : Type
  Up : Type
  Down : Type
  p : Port Input Output Up Down
  solver : Solver p
  goal : Q → Input → Output

def select (choices : Cover J) (q : Cover Q) (menu : J → Offer Q)
    (allowed : J → Bool) (fee : J → Nat) :=
  Facet.pick choices (fun i => allowed i && (menu i).solver.test q (menu i).goal) fee

theorem cheapest (choices : Cover J) (q : Cover Q) (menu : J → Offer Q)
    (allowed : J → Bool) (fee : J → Nat) :
    Facet.Optimal (fun i => allowed i = true ∧ Can (menu i).p (menu i).goal) fee
      (select choices q menu allowed fee) :=
  Facet.optimal _ _ fun i => by simp only [Bool.and_eq_true,(menu i).solver.correct]

end Koto.Grove
