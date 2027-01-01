import TernBlock

namespace Koto.Tern
open Braid Facet
variable {E S I B P : Type} {v k : Nat} [NeZero k]

abbrev Image (v k : Nat) := Vector Bool (v*k)

def load (im : Image v k) (i : Fin v) (j : Fin k) := read im (index i j)

/-- A call chooses a version at the point of use. A log can have
multiple entries for one name. The cost is logical vector reads. -/
inductive Execute (m : Machine E (Fin k) S) (im : Image v k) :
    S → List (E × Fin v) → Nat → Prop where
  | start (x) (h : m.root x) : Execute m im x [] 0
  | call {x y l n} (t : Execute m im x l n) (e : E) (i : Fin v) (j : Fin k)
      (a : m.step x e j (load im i j).1 y) : Execute m im y ((e,i)::l) (n+(load im i j).2)

variable (m : Machine E (Fin k) S) (c : Fin v → Fin k → Bool)

theorem direct (x l n) :
    Execute m (flat c) x l n ↔ m.Live c x l ∧ n = l.length := by
  constructor
  · intro t
    induction t with
    | start x h => exact ⟨.start x h,rfl⟩
    | call _ e i j a ih =>
      simp only [load,Braid.one] at a
      exact ⟨.call ih.1 e i j a,by simp [load,Braid.one,ih.2]⟩
  rintro ⟨t,rfl⟩
  induction t with
  | start x h => exact .start x h
  | call _ e i j a ih =>
    have z : (load (flat c) i j).1 = c i j := by simp [load,Braid.one]
    have h := Execute.call ih e i j (z.symm ▸ a)
    simpa only [load,Braid.one,List.length_cons] using h

variable [NeZero v]

theorem execution (r : Scope E) :
    m.Allows c r ↔ ∀ x l n, Execute m (flat c) x l n → Coherent r l → ¬m.bad x := by
  rw [m.online]
  constructor
  · exact fun h x l n t => h x l ((direct m c x l n).mp t).1
  exact fun h x l t => h x l _ ((direct m c _ _ _).mpr ⟨t,rfl⟩)

namespace Deployment
variable [DecidableEq S] (cs : Cover S) (cv : Cover (B → Fin v)) (ci : Cover (I → Bool))
  (d : Deployment E (Fin k) S B (Fin v) I)

def emit := (solve cs cv ci d).map fun f => flat (fill d.form f)

theorem compiler :
    match emit cs cv ci d with
    | none => ∀ f, ¬d.Valid f
    | some im => ∀ x l n, Execute d.graph.spec im x l n → Coherent (kernel d.group) l →
        ¬d.graph.spec.bad x ∧ n = l.length := by
  have t := correct cs cv ci d
  unfold emit
  cases e : solve cs cv ci d with
  | none => rw [e] at t; exact t
  | some f =>
    rw [e] at t
    intro x l n h a
    exact ⟨(execution _ _ _).mp t x l n h a,((direct _ _ _ _ _).mp h).2⟩

variable (ds : P → Deployment E (Fin k) S B (Fin v) I) (cp : Cover P) (fee : P → Nat)

def select := pick cp (fun i => (solve cs cv ci (ds i)).isSome) fee

omit [NeZero k] in
theorem minimum :
    Optimal (fun i => ∃ f, (ds i).Valid f) fee (select cs cv ci ds cp fee) :=
  optimal cp fee (fun _ => possible cs cv ci _)

end Deployment
end Koto.Tern
