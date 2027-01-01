import FacetBasis

namespace Koto.Facet
open Braid
variable {Q E S A V : Type}

variable {T I J X : Type} {n h : Nat}
  {ct : Cover T} {ci : Cover I} {cj : Cover J}
  {f : I → T → Bool} {d : J → T → Bool} {v : T → Bool}

def assignments (c : Cover X) : (k : Nat) → Cover (Fin k → X)
  | 0 => ⟨[fun i => Fin.elim0 i],fun f => List.mem_singleton.mpr (funext fun i => Fin.elim0 i)⟩
  | k+1 =>
    let a := cross c (assignments c k)
    ⟨a.items.map (fun p => Fin.cases p.1 p.2),fun f =>
      List.mem_map.mpr ⟨(f 0,fun i => f i.succ),a.full _,by
        funext i
        refine Fin.cases ?_ (fun j => ?_) i <;> simp⟩⟩

def proposal (a : Layout J n) (cj : Cover J) (d : J → T → Bool) (q : Fin h → Fin n) :=
  basisBits cj d (fun i => a.unpack (q i))

def synth (ct : Cover T) (ci : Cover I) (cj : Cover J) (a : Layout J n)
    (f : I → T → Bool) (d : J → T → Bool) (v : T → Bool) (h : Nat) :=
  (assignments (indices n) h).items.find? fun q =>
    canChange ct (combine ci (indices h)) cj (Sum.elim f (proposal a cj d q)) d v

variable {a : Layout J n} {q : Fin h → Fin n}

theorem found (p : synth ct ci cj a f d v h = some q) :
    CoverBy (groups f) (groups d) (meaning v) (groups (proposal a cj d q)) := by
  unfold synth at p
  have e := List.find?_some p
  exact validBits.mp e

theorem complete (r : Reduced (groups d)) :
    (∃ q, synth ct ci cj a f d v h = some q) ↔
    Width (groups f) (groups d) (meaning v) (Fin h) := by
  classical
  constructor
  · rintro ⟨q,e⟩
    exact (exactWidth r).mpr ⟨_,found e⟩
  intro w
  obtain ⟨B,c⟩ := widthLower r w
  let pickRow := fun i j => decide (part (B i) (groups d j))
  let k := fun i => a.pack (pickRow i)
  have eq : groups (fun i => a.unpack (k i)) = fun i j => part (B i) (groups d j) := by
    funext i j
    simp only [k,pickRow,a.restore,groups,meaning]
    apply propext
    exact ⟨of_decide_eq_true, fun p => decide_eq_true p⟩
  have l : canChange ct (combine ci (indices h)) cj
      (Sum.elim f (proposal a cj d k)) d v = true := by
    rw [validBits,proposal,basisOK,eq]
    exact close c
  cases e : synth ct ci cj a f d v h with
  | some q => exact ⟨q,rfl⟩
  | none =>
    unfold synth at e
    have no := List.find?_eq_none.mp e k ((assignments (indices n) h).full _)
    simp [l] at no

end Koto.Facet
