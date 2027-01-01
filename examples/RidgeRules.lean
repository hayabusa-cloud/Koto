import RidgeWidth

/-! A rule needs only a finite premise and a finite choice. A premise with
no choice forbids a joint merge. A choice with no premise requires a merge. -/
namespace Koto.Ridge
open Grove
variable {I : Type} {s : System I}

abbrev Clause (s : System I) := List s.Atom
abbrev Rule (s : System I) := Clause s × Clause s
abbrev Has (p : s.Rel) (a : s.Atom) := p a.1 a.2.1 a.2.2
def Hit (p : s.Rel) (c : Clause s) := ∃ a ∈ c, Has p a
def Honors (p : s.Rel) (d : Rule s) := (∀ a ∈ d.1, Has p a) → Hit p d.2

def Works (s : System I) (need : Clause s → Prop) (p : s.Rel) :=
  s.Legal p ∧ ∀ c, need c → Hit p c

def quota (s : System I) (k : I → Nat) (c : Clause s) :=
  ∃ i, ∃ (xs : List (s.Val i)), xs.length = k i + 1 ∧
    c = (collisions xs).map fun a => (⟨i,a⟩ : s.Atom)

theorem quotaLaw {k : I → Nat} {p : s.Rel} :
    Works s (quota s k) p ↔ s.Legal p ∧ ∀ i, Names (p i) (k i) := by
  constructor
  · rintro ⟨ok,h⟩
    refine ⟨ok,fun i => (width (ok.1.eqv i)).mpr (pigeon.mpr ?_)⟩
    intro xs len
    obtain ⟨a,w,b⟩ := h _ ⟨i,xs,len,rfl⟩
    obtain ⟨t,v,rfl⟩ := List.mem_map.mp w
    exact ⟨t,v,b⟩
  rintro ⟨ok,h⟩
  refine ⟨ok,?_⟩
  rintro _ ⟨i,xs,len,rfl⟩
  obtain ⟨a,v,b⟩ := pigeon.mp (bounded (h i)) xs len
  exact ⟨⟨i,a⟩,List.mem_map.mpr ⟨a,v,rfl⟩,b⟩

inductive Law (s : System I) (need : Clause s → Prop) : Rule s → Prop where
  | refl (i) (x : s.Val i) : Law s need ([],[⟨i,x,x⟩])
  | sym (i) (x y : s.Val i) : Law s need ([⟨i,x,y⟩],[⟨i,y,x⟩])
  | chain (i) (x y z : s.Val i) : Law s need ([⟨i,x,y⟩,⟨i,y,z⟩],[⟨i,x,z⟩])
  | use (i j) (f) (w : s.use i j f) (x y : s.Val i) :
      Law s need ([⟨i,x,y⟩],[⟨j,f x,f y⟩])
  | forbid (i) (x : s.Val i) (ys : List (s.Val i))
      (bad : ¬(s.test i).ok (fun y => y ∈ ys)) :
      Law s need (ys.map (fun y => ⟨i,x,y⟩),[])
  | choose (c) (w : need c) : Law s need ([],c)

theorem presentation {need : Clause s → Prop} {p : s.Rel} (fin : ∀ i, Finitary (s.test i)) :
    Works s need p ↔ ∀ d, Law s need d → Honors p d := by
  constructor
  · rintro ⟨⟨k,t⟩,h⟩ d rule a
    cases rule with
    | refl i x => exact ⟨_,List.mem_cons_self,(k.eqv i).refl x⟩
    | sym i x y => exact ⟨_,List.mem_cons_self,(k.eqv i).symm (a _ List.mem_cons_self)⟩
    | chain i x y z =>
      exact ⟨_,List.mem_cons_self,(k.eqv i).trans (a _ List.mem_cons_self)
        (a _ (List.mem_cons_of_mem _ List.mem_cons_self))⟩
    | use i j f u x y =>
      exact ⟨_,List.mem_cons_self,k.lift i j f u x y (a _ List.mem_cons_self)⟩
    | forbid i x ys bad =>
      exact False.elim (bad ((s.test i).shrink (t i x)
        (fun y v => a _ (List.mem_map.mpr ⟨y,v,rfl⟩))))
    | choose c w => exact h c w
  intro h
  have one {l : Clause s} {a : s.Atom} (r : Law s need (l,[a]))
      (v : ∀ b ∈ l, Has p b) : Has p a := by
    obtain ⟨b,m,w⟩ := h _ r v
    exact List.mem_singleton.mp m ▸ w
  refine ⟨⟨⟨fun i => ⟨?_,?_,?_⟩,?_⟩,?_⟩,fun c w => h _ (.choose c w) (by simp)⟩
  · exact fun x => one (.refl i x) (by simp)
  · intro x y a
    exact one (.sym i x y) (by simpa using a)
  · intro x y z a b
    exact one (.chain i x y z) (by simp [Has,a,b])
  · intro i j f u x y a
    exact one (.use i j f u x y) (by simpa using a)
  intro i x
  apply fin i
  intro ys v
  refine Classical.byContradiction fun bad => ?_
  obtain ⟨_,m,_⟩ := h _ (.forbid i x ys bad) (by simpa using v)
  exact List.not_mem_nil m

end Koto.Ridge
