import LoomMaximal

/-! Compactness with arbitrary sets of cells and tests. Each cell has
its own finite menu. Only the dependency list of each test is finite. -/
namespace Koto.Loom

open Chain

variable {X D R : Type}

def Local (t : (X → D) → Prop) :=
  ∃ l : List X, ∀ f g, (∀ x ∈ l, f x = g x) → t f → t g

namespace Pins

variable (test : R → (X → D) → Prop)

def Fits (f : X → D) (ps : List (X × D)) := ∀ p ∈ ps, f p.1 = p.2
def Good (p : Family (X × D)) := ∀ ps : List (X × D), (∀ a ∈ ps, p a) →
  ∀ rs : List R, ∃ f, Fits f ps ∧ ∀ r ∈ rs, test r f

variable {test} {p : Family (X × D)}

theorem reject (a : X × D) (bad : ¬Good test (add p a)) :
    ∃ ps : List (X × D), (∀ b ∈ ps, p b) ∧ ∃ rs : List R,
      ∀ f, Fits f ps → (∀ r ∈ rs, test r f) → f a.1 ≠ a.2 := by
  classical
  apply Classical.byContradiction
  intro no
  apply bad
  intro ps sub rs
  let l := ps.filter fun b => decide (p b)
  have ok : ∀ b ∈ l, p b := fun _ h => of_decide_eq_true (List.mem_filter.mp h).2
  apply Classical.byContradiction
  intro fail
  apply no
  refine ⟨l,ok,rs,?_⟩
  intro f fit t eq
  apply fail
  refine ⟨f,?_,t⟩
  intro b m
  rcases sub b m with h|rfl
  · exact fit _ (List.mem_filter.mpr ⟨m,decide_eq_true h⟩)
  exact eq

theorem avoid (x : X) (ds : List D) (bad : ∀ d ∈ ds, ¬Good test (add p (x,d))) :
    ∃ ps : List (X × D), (∀ b ∈ ps, p b) ∧ ∃ rs : List R,
      ∀ f, Fits f ps → (∀ r ∈ rs, test r f) → f x ∉ ds := by
  induction ds with
  | nil => exact ⟨[],by simp,[],by simp⟩
  | cons d ds ih =>
    obtain ⟨ps,hp,rs,hr⟩ := reject _ (bad d (by simp))
    obtain ⟨qs,hq,ss,hs⟩ := ih fun e m => bad e (.tail _ m)
    refine ⟨ps ++ qs, List.forall_mem_append.mpr ⟨hp,hq⟩,rs ++ ss,?_⟩
    intro f fit ok h
    obtain ⟨fp,fq⟩ := List.forall_mem_append.mp fit
    obtain ⟨fr,fs⟩ := List.forall_mem_append.mp ok
    exact (List.mem_cons.mp h).elim (hr f fp fr) (hs f fq fs)

end Pins

open Pins

theorem compact (test : R → (X → D) → Prop) (fin : ∀ r, Local (test r))
    (menu : X → List D) (bounds : ∀ x, ∃ r, ∀ f, test r f → f x ∈ menu x) :
    (∃ f, ∀ r, test r f) ↔ ∀ rs : List R, ∃ f, ∀ r ∈ rs, test r f := by
  constructor
  · rintro ⟨f,h⟩ rs
    exact ⟨f,fun r _ => h r⟩
  intro sat
  have zero : Good test fun _ => False := by
    intro ps sub rs
    obtain ⟨f,h⟩ := sat rs
    exact ⟨f,fun a m => False.elim (sub a m),h⟩
  have lim : ∀ C, line C → (∀ p, C p → Good test p) → Good test (join C) := by
    intro C lin h ps sub
    obtain ⟨p,hp,m⟩ := cover lin ps sub
    rcases hp with hp|rfl
    · exact h p hp ps m
    exact zero ps m
  obtain ⟨p,good,maximal⟩ := Chain.maximal _ zero lim
  have total : ∀ x, ∃ d, p (x,d) := by
    intro x
    apply Classical.byContradiction
    intro bad
    obtain ⟨ps,hp,rs,hr⟩ := avoid (test := test) (p := p) x (menu x)
      fun d _ h => bad ⟨d,maximal _ h⟩
    obtain ⟨r,h⟩ := bounds x
    obtain ⟨f,fit,ok⟩ := good ps hp (r :: rs)
    exact hr f fit (fun i m => ok i (.tail _ m)) (h f (ok r (by simp)))
  let f := fun x => (total x).choose
  refine ⟨f,?_⟩
  intro r
  obtain ⟨l,h⟩ := fin r
  have ok : ∀ a ∈ l.map (fun x => (x,f x)), p a := by
    intro a m
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp m
    exact (total x).choose_spec
  obtain ⟨g,fit,k⟩ := good _ ok [r]
  exact h g f (fun x m => fit (x,f x) (List.mem_map.mpr ⟨x,m,rfl⟩)) (k r (by simp))

end Koto.Loom
