import PennonSearch

namespace Koto.Pennon.Groups
open Skiff Braid
variable {I : Type} {A : I → Type} {K W : Type}

abbrev Port (A : I → Type) := Option (Sigma A)
abbrev Tuple (A : I → Type) := (i : I) → A i

/-- All readers are independent. The publisher needs some reader
from each group. Groups may have different sets of alternatives. -/
def gate (A : I → Type) : Plant (Port A) (Port A) where
  name := some
  ready
    | none, u => ∀ i, ∃ x, u (some ⟨i,x⟩)
    | some _, _ => True
  mono := by
    intro e u v l ok
    cases e with
    | none => exact fun i => (ok i).imp fun _ t => l _ t
    | some => trivial

theorem readers (c : Cover (Sigma A)) {u} (h : ¬u none) :
    (gate A).Public u := by
  apply Plant.recover.mpr
  constructor
  · refine ⟨c.items.map some,?_⟩
    rintro (_|i) t
    · exact (h t).elim
    · exact List.mem_map.mpr ⟨_,c.full i,rfl⟩
  rintro (_|i) t
  · exact (h t).elim
  · let v := add (some i) (empty (Port A))
    have r : (gate A).Reach v := .more (.stop _) trivial
    exact ⟨v,⟨_,r,identity (p := gate A) rfl _⟩,fun _ z =>
      (z.resolve_right (fun b => b)).symm ▸ t,Or.inl rfl⟩

theorem prior (v : Positive (gate A).Public none) :
    ∀ i, ∃ x, v.val (some ⟨i,x⟩) := by
  obtain ⟨_,⟨u,h,rfl⟩,m⟩ := v
  change ∀ i, ∃ x, (gate A).view u (some ⟨i,x⟩)
  rw [identity (p := gate A) rfl] at m ⊢
  induction h with
  | stop => contradiction
  | @more t j _ h ih =>
    rcases m with rfl|z
    · exact fun i => (h i).imp fun _ e => Or.inr e
    · exact fun i => (ih z i).imp fun _ e => Or.inr e

theorem missing {p} (u : Negative (gate A).Public p) :
    p = none ∧ ∃ i, ∀ x, ¬u.val (some ⟨i,x⟩) := by
  classical
  obtain ⟨_,⟨v,h,rfl⟩,_,b⟩ := u
  change p = none ∧ ∃ i, ∀ x, ¬(gate A).view v (some ⟨i,x⟩)
  rw [identity (p := gate A) rfl] at b ⊢
  have blocked : ¬(gate A).ready p v :=
    fun r => b ⟨_,h.more r,identity (p := gate A) rfl _⟩
  cases p with
  | some => exact (blocked trivial).elim
  | none =>
    obtain ⟨i,n⟩ := Classical.not_forall.mp blocked
    exact ⟨rfl,i,fun x y => n ⟨x,y⟩⟩

def without (A : I → Type) (i : I) : Mark (Port A)
  | none => False
  | some z => z.fst ≠ i

def graph (x : Tuple A) : Mark (Port A)
  | none => False
  | some z => x z.fst = z.snd

def minus (c : Cover (Sigma A)) (i : I) : Negative (gate A).Public none :=
  ⟨without A i,readers c id,id,by
    intro r
    obtain ⟨x,z⟩ := prior (A := A) ⟨_,r,Or.inl rfl⟩ i
    exact (z.resolve_left (by simp)) rfl⟩

def plus (c : Cover (Sigma A)) (x : Tuple A) : Positive (gate A).Public none :=
  ⟨add none (graph x),by
    obtain ⟨v,h,g⟩ := readers c (u := graph x) id
    rw [identity (p := gate A) rfl] at g
    subst v
    exact ⟨_,h.more (show (gate A).ready none (graph x) from fun i => ⟨x i,rfl⟩),
      identity (p := gate A) rfl _⟩,Or.inl rfl⟩

/-- Each key must distinguish every combination in its assigned groups. -/
def Packing (A : I → Type) (K W : Type) :=
  ∃ (slot : I → K) (code : K → Tuple A → W),
    ∀ k x y, code k x = code k y → ∀ i, slot i = k → x i = y i

theorem necessity (c : Cover (Sigma A)) (s : Search (gate A).Public K W) :
    Packing A K W := by
  obtain ⟨ask,reply,find⟩ := s
  refine ⟨fun i => ask none (minus c i),fun k x => reply none k (plus c x),?_⟩
  intro k x y eq i e
  subst k
  obtain ⟨j,away,hit⟩ := find none (minus c i) (plus c y)
  match j with
  | none => exact (away (Or.inl rfl)).elim
  | some ⟨t,z⟩ =>
    have a : t = i := Classical.byContradiction fun n => away (Or.inr n)
    subst t
    have l : x i = z := (hit (plus c x) eq).resolve_left (by simp)
    have r : y i = z := (hit (plus c y) rfl).resolve_left (by simp)
    exact l.trans r.symm

theorem sufficient [Nonempty W] (g : Packing A K W) :
    Search (gate A).Public K W := by
  classical
  obtain ⟨slot,code,inj⟩ := g
  let pick (v : Positive (gate A).Public none) : Tuple A := fun i => (prior v i).choose
  let reply : ∀ p, K → Positive (gate A).Public p → W
    | none, k, v => code k (pick v)
    | some _, _, _ => Classical.choice (inferInstance : Nonempty W)
  refine ⟨fun _ u => slot (missing u).2.choose,reply,?_⟩
  intro p u v
  cases (missing u).1
  let i := (missing u).2.choose
  refine ⟨some ⟨i,pick v i⟩,fun h =>
    (missing u).2.choose_spec _ (h.resolve_left (by simp)),?_⟩
  intro y eq
  have a : pick y i = pick v i := inj (slot i) (pick y) (pick v) eq i rfl
  rw [← a]
  exact (prior y i).choose_spec

theorem product [Nonempty W] (c : Cover (Sigma A)) :
    (∃ d : Law (Port A) K W, Same (direct d) (gate A)) ↔ Packing A K W :=
  fixed.trans ⟨necessity c,sufficient⟩

end Koto.Pennon.Groups
