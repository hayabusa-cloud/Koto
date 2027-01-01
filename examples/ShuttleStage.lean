import ShuttleCompile

namespace Koto.Shuttle
open Braid

variable {n m k : Nat} {V G : Type}

abbrev Cell (n : Nat) (V : Type) := Bool × V × Fin n
abbrev Page (n m : Nat) (V : Type) := Vector (Cell n V) (n*m)

structure Image (n m k : Nat) (G V : Type) where
  older : G → Page n m V
  newer : Fin n → G → Page n m V
  beginCut : Fin n → G → Vector G (n*k)
  endCut : Fin n → G → Vector (Fin n) (n*n)

variable [NeZero n] [NeZero m] [NeZero k]
  {W : World (Fin n) (Fin m) V} (E : Engine W G (Fin k))

def page (W : World (Fin n) (Fin m) V) (g : Gate (Fin n) (Fin m)) : Page n m V :=
  flat fun q a => (g q a,W.answer q a,W.next q a)

def bake : Image n m k G V where
  older g := page W (E.keep g)
  newer s g := page W (E.freeMove s g)
  beginCut s g := flat (E.renew s g)
  endCut s g := flat (E.install s g)

omit [NeZero n] [NeZero k] in
theorem hot (W : World (Fin n) (Fin m) V) (g : Gate (Fin n) (Fin m)) (x : Fin n) (a : Fin m) :
    let r := read (page W g) (index x a)
    r.1.1 = g x a ∧ (r.1.2,r.2) = read (direct W) (index x a) ∧ r.2 = 1 := by
  simp [page,direct,one]

abbrev Machine (n : Nat) (G : Type) := State (Fin n) G

def serve (p : Machine n G) (put : Fin n → Machine n G)
    (a : Fin m) (r : Cell n V × Nat) : Out (Fin n) G (Fin m) V × Nat :=
  (if r.1.1 then (put r.1.2.2,[(a,r.1.2.1)]) else (p,[]),r.2)

/-- Page selection is static in the local control. A rejected client
request pays the read. A control command out of phase is ignored. -/
def execute (I : Image n m k G V) (p : Machine n G) (c : Call (Fin m) (Fin k)) :
    Out (Fin n) G (Fin m) V × Nat :=
  match p,c with
  | .openPair s g x y,.first a =>
    serve p (fun i => .openPair s g i y) a (read (I.older g) (index x a))
  | .openPair s g x y,.second b =>
    serve p (.openPair s g x) b (read (I.newer s g) (index y b))
  | .openPair s g x y,.send d =>
    let r := read (I.beginCut s g) (index y d)
    ((.travel s g x y r.1 y,[]),r.2)
  | .travel s g x y h t,.first a =>
    serve p (fun i => .travel s g i y h t) a (read (I.older g) (index x a))
  | .travel s g x y h t,.second b =>
    serve p (.travel s g x y h) b (read (I.older h) (index t b))
  | .travel s g x y h t,.receive =>
    let r := read (I.endCut s g) (index x y)
    ((.openPair y h t r.1,[]),r.2)
  | _,_ => ((p,[]),0)

def charge (p : Machine n G) (c : Call (Fin m) (Fin k)) : Nat :=
  match p,c with
  | .openPair ..,.receive | .travel ..,.send _ => 0
  | _,_ => 1

theorem compiled (p : Machine n G) (c : Call (Fin m) (Fin k)) :
    execute (bake E) p c = (tick E p c,charge p c) := by
  cases p <;> cases c <;> simp [execute,bake,serve,page,tick,charge,one]

def machine (I : Image n m k G V) :
    Machine n G → List (Call (Fin m) (Fin k)) → Out (Fin n) G (Fin m) V × Nat
  | p,[] => ((p,[]),0)
  | p,c::cs =>
    let a := execute I p c
    let b := machine I a.1.1 cs
    ((b.1.1,a.1.2 ++ b.1.2),a.2 + b.2)

def price : Machine n G → List (Call (Fin m) (Fin k)) → Nat
  | _,[] => 0
  | p,c::cs => charge p c + price (tick E p c).1 cs

theorem traceCost (p : Machine n G) (cs : List (Call (Fin m) (Fin k))) :
    machine (bake E) p cs = (run E p cs,price E p cs) := by
  induction cs generalizing p with
  | nil => rfl
  | cons c cs ih => rw [machine,compiled]; simp only [ih]; rfl

theorem endToEnd (s : Fin n) (g : G) (cs : List (Call (Fin m) (Fin k))) :
    let r := machine (bake E) (.openPair s g s s) cs
    r.2 = price E (.openPair s g s s) cs ∧
    r.1.2.map Prod.snd = replies W s (r.1.2.map Prod.fst) ∧
    Same W (reach W s (r.1.2.map Prod.fst)) (observe E r.1.1) := by
  rw [traceCost]
  exact ⟨rfl,replay E s g cs⟩

end Koto.Shuttle
