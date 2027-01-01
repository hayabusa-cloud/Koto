import GrovePrincipal

namespace Koto.Grove.System
open Koto.Braid
variable {I : Type} {s : System I}

abbrev Atom (s : System I) := (i : I) × s.Val i × s.Val i

structure Menu (s : System I) where
  atoms : Cover s.Atom
  vals : ∀ i, Cover (s.Val i)
  uses : ∀ i, List ((j : I) × (s.Val i → s.Val j))
  listed : ∀ i j f, (⟨j,f⟩ : (k : I) × (s.Val i → s.Val k)) ∈ uses i ↔ s.use i j f
  check : ∀ i, (s.Val i → Bool) → Bool
  checked : ∀ i p, check i p = true ↔ (s.test i).ok (fun x => p x = true)

abbrev mem (l : List s.Atom) : s.Rel := fun i x y => ⟨i,x,y⟩ ∈ l

def targets (m : s.Menu) (i : I) (x y : s.Val i) : List s.Atom :=
  (m.uses i).map fun f => ⟨f.1,f.2 x,f.2 y⟩

variable [DecidableEq s.Atom] (m : s.Menu)

def extend (l : List s.Atom) (i : I) (x y : s.Val i) :=
  ((m.vals i).items.filter (fun z => decide (mem l i y z))).map
    fun z => (⟨i,x,z⟩ : s.Atom)

def next (l : List s.Atom) :=
  (m.atoms.items.map fun a => (⟨a.1,a.2.1,a.2.1⟩ : s.Atom)) ++
    l.flatMap fun a =>
      ⟨a.1,a.2.2,a.2.1⟩ :: (extend m l a.1 a.2.1 a.2.2 ++ targets m a.1 a.2.1 a.2.2)

theorem exactStep {l : List s.Atom} : next m l ⊆ l ↔ s.Closed (mem l) := by
  constructor
  · intro sub
    have more {i} {x y : s.Val i} (h : mem l i x y) :
        (⟨i,y,x⟩ :: (extend m l i x y ++ targets m i x y)) ⊆ l := by
      intro b p
      exact sub (List.mem_append_right _ (List.mem_flatMap.mpr ⟨⟨i,x,y⟩,h,p⟩))
    constructor
    · intro i
      constructor
      · intro x
        exact sub (List.mem_append_left _ (List.mem_map.mpr ⟨⟨i,x,x⟩,m.atoms.full _,rfl⟩))
      · intro x y h
        exact more h List.mem_cons_self
      · intro x y z a b
        exact more a (List.mem_cons_of_mem _ (List.mem_append_left _
          (List.mem_map.mpr ⟨z,List.mem_filter.mpr ⟨(m.vals i).full _,decide_eq_true b⟩,rfl⟩)))
    intro i j f v x y h
    exact more h (List.mem_cons_of_mem _ (List.mem_append_right _
      (List.mem_map.mpr ⟨⟨j,f⟩,(m.listed _ _ _).mpr v,rfl⟩)))
  intro c
  intro v hv
  rcases List.mem_append.mp hv with r|g
  · obtain ⟨⟨i,x,y⟩,_,rfl⟩ := List.mem_map.mp r
    exact (c.eqv i).refl x
  obtain ⟨⟨i,x,y⟩,a,b⟩ := List.mem_flatMap.mp g
  change mem l i x y at a
  rcases List.mem_cons.mp b with e|b
  · subst v
    exact (c.eqv i).symm a
  rcases List.mem_append.mp b with h|h
  · obtain ⟨z,f,rfl⟩ := List.mem_map.mp h
    have k := (List.mem_filter.mp f).2
    exact (c.eqv i).trans a (of_decide_eq_true k)
  obtain ⟨⟨j,f⟩,v,rfl⟩ := List.mem_map.mp h
  exact c.lift i j f ((m.listed i j f).mp v) x y a

theorem extendIn {l : List s.Atom} {p : s.Rel} (c : s.Closed p) (a : s.Le (mem l) p) :
    s.Le (mem (next m l)) p := by
  suffices w : ∀ v ∈ next m l, p v.1 v.2.1 v.2.2 from fun i x y h => w ⟨i,x,y⟩ h
  intro v hv
  rcases List.mem_append.mp hv with r|g
  · obtain ⟨⟨i,x,y⟩,_,rfl⟩ := List.mem_map.mp r
    exact (c.eqv i).refl x
  obtain ⟨⟨i,x,y⟩,u,b⟩ := List.mem_flatMap.mp g
  have w := a i x y u
  rcases List.mem_cons.mp b with e|b
  · subst v
    exact (c.eqv i).symm w
  rcases List.mem_append.mp b with h|h
  · obtain ⟨z,f,rfl⟩ := List.mem_map.mp h
    have k := (List.mem_filter.mp f).2
    exact (c.eqv i).trans w (a i y z (of_decide_eq_true k))
  obtain ⟨⟨j,f⟩,v,rfl⟩ := List.mem_map.mp h
  exact c.lift i j f ((m.listed i j f).mp v) x y w

def saturate : Nat → List s.Atom → List s.Atom
  | 0,l => l
  | n+1,l =>
    match (next m l).find? (fun a => decide (a ∉ l)) with
    | none => l
    | some a => saturate n (a::l)

def force (i : I) (x y : s.Val i) := saturate m m.atoms.items.length [⟨i,x,y⟩]

theorem saturation {i} {x y : s.Val i} {n} {l : List s.Atom}
    (seed : mem l i x y) (sub : s.Le (mem l) (s.Force i x y))
    (nd : l.Nodup) (room : m.atoms.items.length < l.length + n) :
    mem (saturate m n l) = s.Force i x y := by
  induction n generalizing l with
  | zero =>
    have := nd.length_le_of_subset (fun a _ => m.atoms.full a)
    omega
  | succ n ih =>
    rw [saturate]
    split
    next e =>
      have c : s.Closed (mem l) := by
        apply (exactStep m).mp
        intro v hv
        simpa using List.find?_eq_none.mp e v hv
      exact funext fun j => funext fun a => funext fun b =>
        propext ⟨sub j a b,s.leastForce c seed j a b⟩
    next v e =>
      have fresh : v ∉ l := by simpa using List.find?_some e
      have added := List.mem_of_find?_eq_some e
      apply ih (List.mem_cons_of_mem _ seed) _ (List.nodup_cons.mpr ⟨fresh,nd⟩)
        (by simp only [List.length_cons]; omega)
      intro j a b z
      rcases List.mem_cons.mp z with h|h
      · subst v
        exact extendIn m (s.closedForce i x y) sub j a b added
      exact sub j a b h

theorem forced (i : I) (x y : s.Val i) : mem (force m i x y) = s.Force i x y := by
  apply saturation m List.mem_cons_self _ (by simp) (by simp)
  intro j a b h
  have e := List.mem_singleton.mp h
  cases e
  exact .seed

end Koto.Grove.System
