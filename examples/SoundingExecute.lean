import SoundingTape

namespace Koto.Sounding
open Braid Facet

variable {A E X Q C : Type} {u t m cap n : Nat} {H : Fin u → Type}
  {source : Network A E} {cs : Cover C} {bus : Bus H cap}
  {d : Device X Q (Fin m)} {g : Game X Q (Fin m)}
  {p : Fin t → Fin cap} {take : A → Option (Entry C (Rows u t) X)}

/-- Execution guarantees for an installed array. At least one run
exists and every run settles the obligation within the budget. -/
def Realizes (g : Game X Q (Fin m)) (n : Nat) (x : X) (tape : Array (Instr Q)) :=
  (∃ w y b cost, Direct g tape x 0 w y b cost) ∧
  (∀ w y b cost, Direct g tape x 0 w y b cost →
    b = g.due x ∧ w.length ≤ n ∧ cost = w.length + 1)

theorem realization {x : X} {script : Code Q (Fin m)}
    (f : Fits n script) (s : Safe g script x) : Realizes g n x (emit n script) := by
  constructor
  · obtain ⟨y,b,k,h,_⟩ := runs (g:=g) f x
    obtain ⟨w,t,_⟩ := h.trace
    exact ⟨w,y,b,_,t.lower f (emitted _)⟩
  intro w y b cost r
  obtain ⟨h,e⟩ := (exactCost f).mp r
  obtain ⟨a,l⟩ := h.run.exact s f
  exact ⟨a,l,e⟩

variable [BEq A] [BEq C]

def deploy (source : Network A E) (take : A → Option (Entry C (Rows u t) X))
    (d : Device X Q (Fin m)) (n : Nat) (bus : Bus H cap) (p : Fin t → Fin cap)
    (c : C) :=
  Vector.ofFn fun word =>
    emit n (program d n (enumerate source take) (Reach.slot bus p) c word)

variable [LawfulBEq A] [LawfulBEq C]

theorem execute (h : Implements d g)
    (ok : columns d n (enumerate source take) cs bus = some p)
    {a c s x} (l : Live (graph source) a) (e : take a = some ⟨c,s,x⟩) :
    let fetched := read (deploy source take d n bus p c) (Reach.slot bus p s)
    fetched.2 = 1 ∧ Realizes g n x fetched.1 := by
  obtain ⟨f,v⟩ := chosen h ok l e
  refine ⟨rfl,?_⟩
  simp [Braid.read,deploy,Vector.get,Vector.ofFn]
  exact realization f v

/-- Executable buffer of words mapped to one contiguous program per
received code. This version is also useful for arbitrary alphabets. -/
def pages {S : Type} (rows : List (Entry C S X)) (f : S → Fin cap)
    (d : Device X Q (Fin m)) (n : Nat) (c : C) :=
  Vector.ofFn fun word => emit n (program d n rows f c word)

omit [BEq A] [LawfulBEq A] in
theorem launched {S : Type} {rows : List (Entry C S X)} {f : S → Fin cap}
    (h : Implements d g) (ok : check d n rows cs (indices cap) f = true)
    {c s x} (l : tableCut rows c s x) :
    Realizes g n x ((pages rows f d n c).get (f s)) := by
  obtain ⟨a,b⟩ := serves h ok l
  simp [pages,Vector.get,Vector.ofFn]
  exact realization a b

end Koto.Sounding
