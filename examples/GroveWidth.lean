import GrovePort
import BraidTable

/-! A canonical return alphabet for each bid. Covers may contain duplicates. -/
namespace Koto.Grove
open Braid
variable {X Y U D Q I K : Type} {n : Nat}

def locate [DecidableEq K] (c : Cover I) (key : I → K) (k : K) :=
  c.items.find? (fun i => decide (key i = k))

theorem locateOK [DecidableEq K] (c : Cover I) (key : I → K) :
    Section key (locate c key) := by
  intro i
  unfold locate
  cases h : c.items.find? (fun j => decide (key j = key i)) with
  | none => exact False.elim (List.find?_eq_none.mp h i (c.full i) (by simp))
  | some j => exact ⟨j,rfl,by have eq := List.find?_some h; exact of_decide_eq_true eq⟩

def unique [DecidableEq I] : List I → List I
  | [] => []
  | x :: xs =>
    let tail := unique xs
    if x ∈ tail then tail else x :: tail

theorem uniqueMem [DecidableEq I] {x : I} {xs : List I} : x ∈ unique xs ↔ x ∈ xs := by
  induction xs with
  | nil => simp [unique]
  | cons y ys ih =>
    simp only [unique,List.mem_cons]
    split
    · next p => exact ⟨fun v => .inr (ih.mp v),fun v => v.elim (fun e => e.symm ▸ p) ih.mpr⟩
    · simp [ih]

theorem uniqueOnce [DecidableEq I] (xs : List I) : (unique xs).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons y ys ih =>
    simp only [unique]
    split
    · exact ih
    · exact List.nodup_cons.mpr ⟨by assumption,ih⟩

variable [DecidableEq U] (cx : Cover X) (cq : Cover Q) (a : X → U) (g : Q → X → Y)

def row (b : U) (q : Q) := cx.items.map (fun x => if a x = b then some (g q x) else none)

theorem sameRow {b : U} {q t : Q} :
    row cx a g b q = row cx a g b t ↔ ∀ x, a x = b → g q x = g t x := by
  rw [row,row,List.map_inj_left]
  constructor
  · intro h x eq
    simpa [eq] using h x (cx.full x)
  intro h x _
  split
  · exact congrArg some (h x (by assumption))
  · rfl

theorem rowLaw {e : U → Q → D} :
    Enough a g e ↔ ∀ b q t, e b q = e b t → row cx a g b q = row cx a g b t := by
  constructor
  · intro h b q t eq
    exact (sameRow cx a g).mpr fun x p => h x q t (p.symm ▸ eq)
  intro h x q t eq
  exact (sameRow cx a g).mp (h _ _ _ eq) x rfl

variable [DecidableEq Y]
def palette (b : U) := unique (cq.items.map (row cx a g b))
def Fits (n : Nat) := ∀ b, (palette cx cq a g b).length ≤ n

theorem rowMem (b : U) (q : Q) : row cx a g b q ∈ palette cx cq a g b :=
  uniqueMem.mpr (List.mem_map.mpr ⟨q,cq.full q,rfl⟩)

theorem lower (h : Capacity a g (Fin n)) : Fits cx cq a g n := by
  obtain ⟨e,ok⟩ := h
  intro b
  obtain ⟨f,s⟩ := sectionExists (e b)
  let decode := fun d => ((f d).map (row cx a g b)).getD []
  have sub : palette cx cq a g b ⊆ (List.finRange n).map decode := by
    intro v mem
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp (uniqueMem.mp mem)
    obtain ⟨t,z,eq⟩ := s q
    refine List.mem_map.mpr ⟨e b q,List.mem_finRange _,?_⟩
    simpa [decode,z] using (rowLaw cx a g).mp ok b t q eq
  simpa [palette] using (uniqueOnce _).length_le_of_subset sub

def label (n : Nat) [NeZero n] (b : U) (q : Q) : Fin n :=
  ⟨(palette cx cq a g b).idxOf (row cx a g b q) % n, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne n))⟩

theorem labelExact [NeZero n] (h : Fits cx cq a g n) {b : U} {q t : Q} :
    label cx cq a g n b q = label cx cq a g n b t ↔ row cx a g b q = row cx a g b t := by
  constructor
  · intro eq
    have ix := fun i => List.idxOf_lt_length_iff.mpr (rowMem cx cq a g b i)
    have e := congrArg Fin.val eq
    simp only [label,Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (ix q) (h b)),
      Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (ix t) (h b))] at e
    exact (List.getElem_idxOf (ix q)).symm.trans
      (by simp only [e]; exact List.getElem_idxOf (ix t))
  · intro eq
    simp only [label,eq]

theorem width [NeZero n] : Capacity a g (Fin n) ↔ Fits cx cq a g n := by
  refine ⟨lower cx cq a g,fun h => ⟨label cx cq a g n,(rowLaw cx a g).mpr ?_⟩⟩
  exact fun _ _ _ eq => (labelExact cx cq a g h).mp eq

end Koto.Grove
