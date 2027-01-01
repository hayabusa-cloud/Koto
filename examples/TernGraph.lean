import TernOpen
import FacetSynthesis
import FacetPlan

/-! Finite executable recursive machines. Edges depend on actual
local answers. A losing state may represent a missing response. -/
namespace Koto.Tern
open Braid
variable {E K S V I P B : Type}

structure Graph (E K S : Type) where
  starts : List S
  calls : S → List (E × K)
  next : S → E → K → Bool → List S
  loses : S → Bool

namespace Graph
variable (m : Graph E K S) (f : E → K → Bool)

def spec : Machine E K S where
  root x := x ∈ m.starts
  step x e k b y := (e,k) ∈ m.calls x ∧ y ∈ m.next x e k b
  bad x := m.loses x = true

def adj (x : S) :=
  (m.calls x).flatMap fun p => m.next x p.1 p.2 (f p.1 p.2)

theorem path (y : S) :
    (∃ l, m.spec.Path f y l) ↔ ∃ x ∈ m.starts, Arrives (m.adj f) x y := by
  constructor
  · rintro ⟨l,h⟩
    induction h with
    | beginAt x g => exact ⟨x,g,.start⟩
    | ask _ e k t ih =>
      obtain ⟨x,a,z⟩ := ih
      exact ⟨x,a,.more z (List.mem_flatMap.mpr ⟨(e,k),t.1,t.2⟩)⟩
  rintro ⟨x,a,z⟩
  induction z with
  | start => exact ⟨[],.beginAt x a⟩
  | more _ k ih =>
    obtain ⟨l,h⟩ := ih
    obtain ⟨⟨e,i⟩,u,v⟩ := List.mem_flatMap.mp k
    exact ⟨_,.ask h e i ⟨u,v⟩⟩

variable [DecidableEq S] (cs : Cover S)

def pass := m.starts.all fun x => (search cs (m.adj f) x).all fun y => !m.loses y

theorem accepted : m.pass f cs = true ↔ m.spec.Safe f := by
  simp only [pass,List.all_eq_true,searched,Bool.not_eq_true']
  constructor
  · intro h y l t
    obtain ⟨x,a,g⟩ := (m.path f y).mp ⟨l,t⟩
    exact Bool.eq_false_iff.mp (h x a y g)
  intro h x a y g
  obtain ⟨l,t⟩ := (m.path f y).mpr ⟨x,a,g⟩
  exact Bool.eq_false_iff.mpr (h y l t)

variable (c : V → K → Bool) (group : E → B) (cv : Cover (B → V))

def check := cv.items.all fun u => m.pass (fun e => c (u (group e))) cs

theorem complete [Nonempty V] :
    m.check cs c group cv = true ↔ m.spec.Allows c (kernel group) := by
  classical
  simp only [check,List.all_eq_true,cv.full,forall_const,accepted]
  constructor
  · intro h u t
    let v := fun b => if p : ∃ i, group i = b then u p.choose else Classical.choice ‹Nonempty V›
    have eq : (fun i => c (v (group i))) = (fun i => c (u i)) := by
      funext i
      have p : ∃ j, group j = group i := ⟨i,rfl⟩
      simp only [v,dite_eq_left p,t p.choose i p.choose_spec]
    exact eq ▸ h v
  exact fun h v => h (fun i => v (group i)) (fun _ _ a => congrArg v a)

end Graph

structure Deployment (E K S B V I : Type) where
  graph : Graph E K S
  group : E → B
  form : Form I V K

namespace Deployment
variable [DecidableEq S] [Nonempty V] (cs : Cover S) (cv : Cover (B → V))
  (ci : Cover (I → Bool)) (m : Deployment E K S B V I)

def Valid (f : I → Bool) :=
  m.graph.spec.Allows (fill m.form f) (kernel m.group)

def solve :=
  ci.items.find? fun f => m.graph.check cs (fill m.form f) m.group cv

theorem correct :
    match solve cs cv ci m with
    | none => ∀ f, ¬m.Valid f
    | some f => m.Valid f := by
  unfold solve
  split
  next h =>
    exact fun f => mt (m.graph.complete cs (fill m.form f) m.group cv).mpr
      (List.find?_eq_none.mp h f (ci.full f))
  next f h =>
    have g := List.find?_some h
    exact (m.graph.complete cs (fill m.form f) m.group cv).mp g

theorem possible : (solve cs cv ci m).isSome = true ↔ ∃ f, m.Valid f := by
  have h := correct cs cv ci m
  cases e : solve cs cv ci m with
  | none =>
    rw [e] at h
    exact ⟨by simp,fun ⟨f,u⟩ => (h f u).elim⟩
  | some f =>
    rw [e] at h
    exact ⟨fun _ => ⟨f,h⟩,fun _ => rfl⟩

end Deployment
end Koto.Tern
