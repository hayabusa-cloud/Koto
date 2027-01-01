import ShuttleInterface

namespace Koto.Shuttle
open Braid
variable {S A V : Type} {M : World S A V} {s q x y t : S} {a b : A}
variable {L N K H : Language A} {u v w z : List A}

variable {G D : Type}

inductive State (S G : Type) where
  | openPair (base : S) (old : G) (first second : S)
  | travel (base : S) (old : G) (first snapshot : S) (fresh : G) (current : S)
  deriving DecidableEq

inductive Call (A D : Type) where
  | first (a : A)
  | second (a : A)
  | send (d : D)
  | receive

variable (E : Engine M G D)

def Valid : State S G → S → Prop
  | .openPair s g x y, t => Together M s (E.lang s g) x y t
  | .travel s g x y k r, t => Flight M s (E.lang s g) x y (E.lang y k) r t

/-- Read out the sequential state without disturbing either worker. -/
def observe : State S G → S
  | .openPair s g x y => E.install s g x y
  | .travel s g x _ _ r => E.install s g x r

theorem observable {p : State S G} (h : Valid E p t) : Same M t (observe E p) := by
  cases p with
  | openPair s g x y => exact Together.readout h (E.correct _ _)
  | travel s g x y k r => exact Together.readout (show Flight M s (E.lang s g) x y (E.lang y k) r t from h).1 (E.correct _ _)

abbrev Out (S G A V : Type) := State S G × List (A × V)

/-- The channel holds one immutable snapshot. Rejected attempts and
out-of-phase control commands leave the machine unchanged. -/
def tick (p : State S G) (c : Call A D) : Out S G A V :=
  match p,c with
  | .openPair s g x y,.first a =>
    if E.keep g x a then (.openPair s g (M.next x a) y,[(a,M.answer x a)]) else (p,[])
  | .openPair s g x y,.second b =>
    if E.freeMove s g y b then (.openPair s g x (M.next y b),[(b,M.answer y b)]) else (p,[])
  | .openPair s g x y,.send d => (.travel s g x y (E.renew s g y d) y,[])
  | .travel s g x y k r,.first a =>
    if E.keep g x a then (.travel s g (M.next x a) y k r,[(a,M.answer x a)]) else (p,[])
  | .travel s g x y k r,.second b =>
    if E.keep k r b then (.travel s g x y k (M.next r b),[(b,M.answer r b)]) else (p,[])
  | .travel s g x y k r,.receive => (.openPair y k r (E.install s g x y),[])
  | _,_ => (p,[])

def Matches (t : S) (r : Out S G A V) :=
  r.2.map Prod.snd = replies M t (r.2.map Prod.fst) ∧
    Valid E r.1 (reach M t (r.2.map Prod.fst))

theorem stays {p : State S G} (h : Valid E p t) : Matches E t (p,[]) := ⟨rfl,h⟩

theorem answered {p : State S G} {v : V}
    (h : v = M.answer t a ∧ Valid E p (M.next t a)) :
    Matches E t (p,[(a,v)]) := ⟨congrArg (fun x => [x]) h.1,h.2⟩

theorem stepSound {p : State S G} (h : Valid E p t) (c : Call A D) :
    Matches E t (tick E p c) := by
  cases p with
  | openPair s g x y =>
    change Together M s (E.lang s g) x y t at h
    cases c with
    | first a =>
      simp only [tick]
      split
      next e => exact answered E (h.older (E.closed _ _) (E.nextOld e))
      exact stays E h
    | second a =>
      simp only [tick]
      split
      next e => exact answered E (h.newer ((E.guard _ _ _ _).mp e))
      exact stays E h
    | send d => exact ⟨rfl,E.launch h⟩
    | receive => exact ⟨rfl,h⟩
  | travel s g x y k r =>
    change Flight M s (E.lang s g) x y (E.lang y k) r t at h
    cases c with
    | first a =>
      simp only [tick]
      split
      next e => exact answered E (h.older (E.closed _ _) (E.nextOld e))
      exact stays E h
    | second b =>
      simp only [tick]
      split
      next e => exact answered E (h.newer (E.closed _ _) (E.nextOld e))
      exact stays E h
    | send _ => exact ⟨rfl,h⟩
    | receive => exact ⟨rfl,delivery h (E.closed _ _) (E.correct _ _)⟩

def run : State S G → List (Call A D) → Out S G A V
  | p,[] => (p,[])
  | p,c::cs =>
    let a := tick E p c
    let b := run a.1 cs
    (b.1,a.2 ++ b.2)

theorem continuationSound {p : State S G} (h : Valid E p t) (cs : List (Call A D)) :
    Matches E t (run E p cs) := by
  induction cs generalizing p t with
  | nil => exact stays E h
  | cons c cs ih =>
    have e := stepSound E h c
    have k := ih e.2
    simp only [run,Matches,List.map_append,repliesAppend,reachAppend]
    exact ⟨by rw [e.1,k.1],k.2⟩

theorem replay (s : S) (g : G) (cs : List (Call A D)) :
    let r := run E (.openPair s g s s) cs
    r.2.map Prod.snd = replies M s (r.2.map Prod.fst) ∧
    Same M (reach M s (r.2.map Prod.fst)) (observe E r.1) := by
  have h := continuationSound E (p:=.openPair s g s s) (Together.start (E.empty s g) M s) cs
  exact ⟨h.1,observable E h.2⟩

end Koto.Shuttle
