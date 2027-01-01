import CairnRelay
import BraidGraph

namespace Koto.Cairn
open Braid

variable {W X R A B : Type}

def pinned (pins : List (X × Bool)) (f : X → Bool) :=
  ∀ x v, (x,v) ∈ pins → f x = v

/-- The extra name is a reference bit, never a new history. Complementing
every variable if necessary restores the original meaning of literal pins. -/
def anchor (pins : List (X × Bool)) (l : List (Edge X)) : List (Edge (Option X)) :=
  pins.map (fun p => ⟨none,some p.1,p.2⟩) ++ l.map (fun e => ⟨some e.a,some e.b,e.diff⟩)

def absolute (g : Option X → Bool) := fun x => g (some x) ^^ g none

theorem reset (f : X → Bool) : absolute (fun x => (x.map f).getD false) = f := by
  funext x
  simp [absolute]

theorem signs (pins : List (X × Bool)) (l : List (Edge X)) (g : Option X → Bool) :
    solution (anchor pins l) g ↔ pinned pins (absolute g) ∧ solution l (absolute g) := by
  have one (x : X) (v : Bool) :
      g (some x) = (g none ^^ v) ↔ absolute g x = v := by
    unfold absolute
    cases g (some x) <;> cases g none <;> cases v <;> decide
  have two (e : Edge X) :
      g (some e.b) = (g (some e.a) ^^ e.diff) ↔ satisfies (absolute g) e := by
    unfold satisfies absolute
    cases g (some e.a) <;> cases g (some e.b) <;> cases g none <;> cases e.diff <;> decide
  simp only [solution,anchor,List.forall_mem_append,List.forall_mem_map]
  exact and_congr
    ⟨fun h x v m => (one x v).mp (h (x,v) m),fun h p m => (one _ _).mpr (h _ _ m)⟩
    ⟨fun h e m => (two e).mp (h e m),fun h e m => (two e).mpr (h e m)⟩

namespace Task

variable (p : Task W X R A B) (cw : Cover W) (cr : Cover R)
  [DecidableEq A] [DecidableEq B]

def constraints : List (Edge X) :=
  ((cross cr (cross cw cw)).items.filter fun t =>
    decide (p.view t.1 t.2.1 = p.view t.1 t.2.2 ∧
      p.answer t.1 t.2.1 ≠ p.answer t.1 t.2.2)).map fun t =>
        ⟨p.sense t.2.1,p.sense t.2.2,true⟩

theorem reflect : relation (p.constraints cw cr) = p.theory := by
  funext x y d
  apply propext
  constructor
  · intro h
    obtain ⟨⟨r,w,z⟩,m,e⟩ := List.mem_map.mp h
    have ok := of_decide_eq_true (List.mem_filter.mp m).2
    cases e
    exact ⟨rfl,r,w,z,rfl,rfl,ok⟩
  rintro ⟨rfl,r,w,z,rfl,rfl,h⟩
  exact List.mem_map.mpr ⟨(r,w,z),List.mem_filter.mpr
    ⟨(cross cr (cross cw cw)).full _,decide_eq_true h⟩,rfl⟩

variable [DecidableEq X] (pins : List (X × Bool)) (seed : X → Bool)

def synth :=
  (contract (fun x => (x.map seed).getD false)
    (anchor pins (p.constraints cw cr))).map absolute

def Correct (f : X → Bool) := pinned pins f ∧ p.Valid f

omit [DecidableEq X] in
theorem translate (g : Option X → Bool) :
    solution (anchor pins (p.constraints cw cr)) g ↔ p.Correct pins (absolute g) := by
  rw [signs,meaning,reflect,Correct,paired]

theorem result :
    match p.synth cw cr pins seed with
    | none => ∀ f, ¬ p.Correct pins f
    | some f => p.Correct pins f ∧ (p.Correct pins seed → f = seed) := by
  let init := fun x : Option X => (x.map seed).getD false
  let edges := anchor pins (p.constraints cw cr)
  have h := exactImage init edges
  change match (contract init edges).map absolute with
    | none => _
    | some _ => _
  cases t : contract init edges with
  | none =>
    rw [t] at h
    intro f ok
    apply h (fun x => (x.map f).getD false)
    apply (p.translate cw cr pins _).mpr
    simpa [reset] using ok
  | some g =>
    rw [t] at h
    refine ⟨(p.translate cw cr pins _).mp h.1,fun ok => ?_⟩
    have b : solution edges init :=
      (p.translate cw cr pins init).mpr (by simpa [reset,init] using ok)
    change absolute g = seed
    rw [h.2 b]
    exact reset seed

theorem success :
    (p.synth cw cr pins seed).isSome = true ↔ ∃ f, p.Correct pins f := by
  have h := p.result cw cr pins seed
  cases e : p.synth cw cr pins seed with
  | none =>
    rw [e] at h
    exact ⟨by simp,fun ⟨f,k⟩ => (h f k).elim⟩
  | some f =>
    rw [e] at h
    exact ⟨fun _ => ⟨f,h.1⟩,fun _ => rfl⟩

end Task
end Koto.Cairn
