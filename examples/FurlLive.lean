import FurlCost

/-! Rebind a running stream by matching the per-port ordered words.
An old position and its new meaning need not have the same index.
All layout choices disappear from the application observation. -/
namespace Koto.FurlLive
open FurlFlow FurlHead FurlQueue FurlEvent FurlRun FurlCost

variable {P X : Type} {f g : Flow} {p r : Nat → P} {x y : Nat → X}
  {c : Cut} {q : FIFO P X}

def Order (p : Nat → P) (c : Cut) (i : P) (l : List Nat) :=
  l.Pairwise (· < ·) ∧ ∀ j, j ∈ l ↔ pending c j ∧ p j = i

def Same (p : Nat → P) (x : Nat → X) (r : Nat → P) (y : Nat → X) (c : Cut) :=
  ∀ i, ∃ l k, Order p c i l ∧ Order r c i k ∧ l.map x = k.map y

theorem unique (l k : List Nat) (a : l.Pairwise (· < ·)) (b : k.Pairwise (· < ·))
    (e : ∀ j, j ∈ l ↔ j ∈ k) : l = k := by
  induction l generalizing k with
  | nil =>
    cases k with
    | nil => rfl
    | cons j t => exact False.elim (by simpa using e j)
  | cons i l ih =>
    cases k with
    | nil => exact False.elim (by simpa using e i)
    | cons j k =>
      obtain ⟨a,u⟩ := List.pairwise_cons.mp a
      obtain ⟨b,v⟩ := List.pairwise_cons.mp b
      have eq : i = j := by
        by_cases h : i = j
        · exact h
        have lt := a j ((List.mem_cons.mp ((e j).mpr (by simp))).resolve_left (Ne.symm h))
        have gt := b i ((List.mem_cons.mp ((e i).mp (by simp))).resolve_left h)
        omega
      subst j
      apply congrArg (i :: ·)
      apply ih k u v
      intro n
      by_cases h : n = i
      · subst n
        exact iff_of_false (fun m => Nat.lt_irrefl _ (a i m)) (fun m => Nat.lt_irrefl _ (b i m))
      simpa [h] using e n

theorem migrate (m : Rep f p x c q) :
    Rep g r y c q ↔ Legal g c ∧ Same p x r y c := by
  constructor
  · intro n
    refine ⟨n.legal,?_⟩
    intro i
    obtain ⟨l,a,u⟩ := m.fifo i
    obtain ⟨k,b,v⟩ := n.fifo i
    exact ⟨l,k,u,v,a.symm.trans b⟩
  rintro ⟨ok,e⟩
  refine ⟨ok,?_⟩
  intro i
  obtain ⟨l,b,a,d⟩ := m.fifo i
  obtain ⟨j,k,u,v,z⟩ := e i
  have eq := unique l j a u.1 (fun n => (d n).trans (u.2 n).symm)
  exact ⟨k,by rw [b,eq,z],v⟩

theorem keep (m : Rep f p x c q) (a : Legal g c)
    (ok : ∀ i, pending c i → p i = r i ∧ x i = y i) : Rep g r y c q := by
  refine (migrate m).mpr ⟨a,?_⟩
  intro i
  obtain ⟨l,_,o,u⟩ := m.fifo i
  refine ⟨l,l,⟨o,u⟩,⟨o,?_⟩,List.map_congr_left (fun j d => (ok j ((u j).mp d).1).2)⟩
  intro j
  rw [u]
  exact and_congr_right fun m => by rw [(ok j m).1]

/- The continuation may use a different protocol, causality and
word representation. The completed prefix stays fixed. -/
variable [DecidableEq P]
theorem resume {w : Nat → P → Prop} {t es ys}
    (m : Rep f p x c q) (a : Legal g c) (b : Same p x r y c)
    (h : Safe g r w) :
    (∃ u, Exec g r w y c q es ys t u) ↔
      RippleCut.Steps (dep g) (events c) es (events t) ∧ ys = receipts r y es :=
  FurlRun.exact h ((migrate m).mpr ⟨a,b⟩)

end Koto.FurlLive
