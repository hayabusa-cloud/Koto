import MosaicFuture

/-! At a move project the causes onto the receiver's menu and normalize.
The cost bound counts explicit supports, not encoding bits. -/
namespace Koto.Mosaic

open Prism

variable {E Y : Type} {p : Order E} {u v w : World E} {i j : E}
  {x y z : List E} {s t : List (List E)}

variable {menu : World E} {g : Test E} {gs : List (Test E)}

def SameTests (p : Order E) (menu : World E) (s t : Basis E) :=
  ∀ gs, Within p menu gs → (May p s gs ↔ May p t gs)

theorem same_iff : Same p menu s t ↔ SameTests p menu s t := by
  rw [Same,← fullAbstraction,← fullAbstraction]
  exact ⟨fun ⟨a,b⟩ v k => ⟨a v k,b v k⟩,fun e =>
    ⟨fun v k => (e v k).mp,fun v k => (e v k).mpr⟩⟩

theorem Same.refl (p : Order E) (menu : World E) (s : Basis E) : Same p menu s s :=
  same_iff.mpr fun _ _ => Iff.rfl

theorem Same.symm (e : Same p menu s t) : Same p menu t s := ⟨e.2,e.1⟩

theorem Same.trans {r : Basis E} (a : Same p menu s t) (b : Same p menu t r) :
    Same p menu s r := same_iff.mpr fun _ h =>
  (same_iff.mp a _ h).trans (same_iff.mp b _ h)

theorem Same.narrow {sub : World E} (a : Same p menu s t) (b : sub ⊑ₚ menu) :
    Same p sub s t := by
  have oneSide {s t : Basis E} (h : Refines p menu s t) : Refines p sub s t := by
    intro x e
    obtain ⟨y,r,d⟩ := h _ e
    exact ⟨y,r,fun i m => d i (b i m)⟩
  exact ⟨oneSide a.1,oneSide a.2⟩

theorem Same.step [DecidableRel p.rel] (e : Same p menu s t) (k : Local p menu g) :
    Same p menu (Mosaic.step p s g) (Mosaic.step p t g) := by
  apply same_iff.mpr
  intro gs m
  rw [← derivative,← derivative]
  apply same_iff.mp e
  intro h r
  rcases List.mem_cons.mp r with rfl|a
  · exact k
  exact m _ a

theorem Same.admit [DecidableRel p.rel] (e : Same p menu s t) (k : Local p menu g) :
    (Mosaic.admit p s g).1 = (Mosaic.admit p t g).1 ∧
    Same p menu (Mosaic.admit p s g).2 (Mosaic.admit p t g).2 := by
  have a := e.step k
  have h := same_iff.mp a [] (fun _ h => by cases h)
  rw [possible,possible] at h
  have f : (Mosaic.step p s g).isEmpty = true ↔ (Mosaic.step p t g).isEmpty = true := by
    simpa using not_congr h
  simp only [Mosaic.admit]
  split <;> rename_i q
  · rw [ite_eq_left (f.mp q)]
    exact ⟨rfl,e⟩
  rw [ite_eq_right (fun z => q (f.mpr z))]
  exact ⟨rfl,a⟩

variable [DecidableRel p.rel]

def menuOf (xs : List E) : World E := fun i => i ∈ xs

def clip (p : Order E) [DecidableRel p.rel] (xs : List E) (x : Support E) :=
  xs.filter (contains p x)

def project (p : Order E) [DecidableRel p.rel] (xs : List E) (s : Basis E) : Basis E :=
  reduce p (s.map (clip p xs))

variable {xs : List E}

theorem onMenu (m : i ∈ xs) : cone p (clip p xs x) i ↔ cone p x i := by
  constructor
  · rintro ⟨j,h,d⟩
    exact closed p x d (contains_iff.mp (List.mem_filter.mp h).2)
  exact fun h => generates p _ _ (List.mem_filter.mpr ⟨m,contains_iff.mpr h⟩)

theorem shrink (p : Order E) [DecidableRel p.rel] (xs : List E) (s : Basis E) :
    Same p (menuOf xs) s (project p xs s) := by
  let m := menuOf xs
  let t := s.map (clip p xs)
  have a : Same p m s t := by
    constructor
    · intro x h
      exact ⟨_,List.mem_map.mpr ⟨x,h,rfl⟩,fun _ d => (onMenu d).mp⟩
    intro y h
    obtain ⟨x,d,rfl⟩ := List.mem_map.mp h
    exact ⟨x,d,fun _ e => (onMenu e).mpr⟩
  have b : Equiv p t (reduce p t) := fun _ c => (reduce_iff c).symm
  exact a.trans ((allEvents.mpr b).narrow fun _ _ => trivial)

theorem clipRefines :
    Refines p (menuOf xs) s t ↔ Covers p (s.map (clip p xs)) (t.map (clip p xs)) := by
  constructor
  · intro f x m
    obtain ⟨a,d,rfl⟩ := List.mem_map.mp m
    obtain ⟨b,e,h⟩ := f a d
    refine ⟨_,List.mem_map.mpr ⟨b,e,rfl⟩,?_⟩
    intro i k
    obtain ⟨r,c⟩ := List.mem_filter.mp k
    exact (onMenu r).mpr (h i r (contains_iff.mp c))
  intro f x m
  obtain ⟨y,k,d⟩ := f _ (List.mem_map.mpr ⟨x,m,rfl⟩)
  obtain ⟨b,e,rfl⟩ := List.mem_map.mp k
  exact ⟨b,e,fun i r q => (onMenu r).mp
    (d _ (List.mem_filter.mpr ⟨r,contains_iff.mpr q⟩))⟩

theorem smallest (h : SameTests p (menuOf xs) s t) :
    (project p xs s).length ≤ t.length := by
  obtain ⟨a,b⟩ := same_iff.mpr h
  have e : Equiv p (s.map (clip p xs)) (t.map (clip p xs)) := fun w c =>
    ⟨cover.mp (clipRefines.mp a) w c,cover.mp (clipRefines.mp b) w c⟩
  simpa [project] using minimum e

end Koto.Mosaic
