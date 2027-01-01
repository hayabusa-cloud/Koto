import SextantExecute

namespace Koto.Sextant
open Sounding

/-- A local contract. Each hidden state fixes a vector of client
decisions. The responders may update their private state after any query. -/
structure Law (X Q V : Type) (r : Nat) where
  queries : Braid.Cover Q
  due : X → V
  move : X → Q → List (Fin r × X)
  total : ∀ x q, ∃ i y, (i,y) ∈ move x q
  keep : ∀ {x q i y}, (i,y) ∈ move x q → due y = due x

namespace Law
variable {X Q V : Type} {r s n : Nat} (d : Law X Q V r)

def game (view : V → Bool) : Game X Q (Fin r) where
  due x := view (d.due x)
  step x q i y := (i,y) ∈ d.move x q
  total := d.total
  keep h := congrArg view (d.keep h)

def Meets (xs : List X) (p : Tree Q V r n) :=
  ∀ x, x ∈ xs → ∀ t, Admits (d.game (fun _ => false)) x t → p.run t = d.due x

def Rich (xs : List X) :=
  ∀ t, ∃ x, x ∈ xs ∧ Admits (d.game (fun _ => false)) x t

variable {d} {xs : List X}

theorem determinate {p v : Tree Q V r n} (rich : d.Rich xs)
    (h : d.Meets xs p) (k : d.Meets xs v) : p.run = v.run := by
  funext t
  obtain ⟨x,e,w⟩ := rich t
  exact (h x e t w).trans (k x e t w).symm

theorem project {p : Tree Q V r n} (h : d.Meets xs p) {x : X} (e : x ∈ xs)
    (view : V → Bool) : Table.observes (d.game view) view p x :=
  fun t a => congrArg view (h x e t a)

theorem leaf {v : V} :
    d.Meets xs (.stop v) ↔ ∀ x, x ∈ xs → v = d.due x := by
  refine ⟨fun h x e => ?_,fun h x e _ _ => h x e⟩
  obtain ⟨t,w⟩ := habitat (d.game (fun _ => false)) x
  exact h x e t w

def branch (d : Law X Q V r) (xs : List X) (q : Q) (i : Fin r) :=
  (xs.flatMap fun x => d.move x q).filterMap fun z =>
    if z.1 == i then some z.2 else none

theorem memBranch {y : X} {q : Q} {i : Fin r} :
    y ∈ d.branch xs q i ↔ ∃ x, x ∈ xs ∧ (i,y) ∈ d.move x q := by
  constructor
  · intro e
    obtain ⟨⟨j,z⟩,h,v⟩ := List.mem_filterMap.mp e
    obtain ⟨x,k,t⟩ := List.mem_flatMap.mp h
    simp at v
    obtain ⟨rfl,rfl⟩ := v
    exact ⟨x,k,t⟩
  rintro ⟨x,k,t⟩
  exact List.mem_filterMap.mpr ⟨(i,y),List.mem_flatMap.mpr ⟨x,k,t⟩,by simp⟩

theorem round {q : Q} {k : Fin r → Tree Q V r n} :
    d.Meets xs (.ask q k) ↔ ∀ i, d.Meets (d.branch xs q i) (k i) := by
  constructor
  · intro h i y m u a
    obtain ⟨x,e,step⟩ := memBranch.mp m
    obtain ⟨t,b,w,z⟩ := extend (g:=d.game (fun _ => false)) (x:=x) (q:=q) (r:=i) step a
    have eq := h x e t b
    rw [Tree.run,w,z,← d.keep step] at eq
    exact eq
  intro h x e t b
  obtain ⟨y,l,a⟩ := unfoldResponse b q
  exact (h _ y (memBranch.mpr ⟨x,e,l⟩) _ a).trans (d.keep l)

end Law
end Koto.Sextant
