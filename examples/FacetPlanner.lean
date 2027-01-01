import FacetContext

namespace Koto.Facet
open Braid
variable {Q E S A V : Type}

variable {T R K I X : Type} {n m u : Nat}
  {a : Layout T n} {b : Layout R m} {ck : Cover K}

/-- Probe a finite alphabet of optional actions and all receipt
bundles. The semantic client can still ask with a predicate on R. -/
def client (a : Layout T n) (b : Layout R m) (ck : Cover K)
    (test : (Fin u → T → Bool) → K → (R → Bool) → Bool) :=
  compareAt a (cross ck (indices m)) (fun x w => test x w.1 (b.unpack w.2))

theorem clientExact (ct : Cover T) {test : (Fin u → T → Bool) → K → (R → Bool) → Bool}
    {v : (Fin u → Bag T) → K → Bag R → Prop}
    (e : ∀ x k z, test x k z = true ↔ v (groups x) k (meaning z)) (i : Fin u) :
    Exact (client a b ck test i) (localView v i) := by
  intro x y
  simp only [client,compareAt,every,beq_iff_eq]
  have check (q : Fin u → Fin n) (w : K × Fin m) (s : T → Bool) :
      test (contextAt a q i s) w.1 (b.unpack w.2) = true ↔
        localView v i (meaning s) (contextBatch ct a q) w.1 (concept b w.2) := by
    rw [e,contextEq ct]
    exact Iff.rfl
  constructor
  · intro h
    funext env k z
    obtain ⟨q,rfl⟩ := allContexts ct a env
    obtain ⟨r,rfl⟩ := express b z
    apply propext
    exact (check q (k,r) x).symm.trans
      ((iff_of_eq (congrArg (fun s => s = true) (h q (k,r)))).trans (check q (k,r) y))
  intro h q w
  apply Bool.eq_iff_iff.mpr
  rw [check,check,h]

variable [BEq Q] [LawfulBEq Q] [BEq S] [LawfulBEq S] [BEq V] [LawfulBEq V]
  {M : World S A V} {d : Network Q E} {s : S} {P : Labels E A V} {row : Q → S}
  {seen : Q → R → Bool} {cr : Cover R} {cs : Cover S} {ca : Cover A}
  {realize : (Fin u → Bag T) → Bag R} {make : (Fin u → T → Bool) → R → Bool}

def trial (M : World S A V) (d : Network Q E) (P : Labels E A V) (row : Q → S)
    (seen : Q → R → Bool) (cr : Cover R) (cs : Cover S) (ca : Cover A)
    (op : K → A) (answer : K → V) (make : (Fin u → T → Bool) → R → Bool)
    (x : Fin u → T → Bool) (k : K) (z : R → Bool) :=
  accepted cr seen d (pass M d P row cs ca (op k) (answer k)) (joinBits (make x) z)

theorem trialIff (model : Model M s (graph d) P row)
    (grows : Grows (graph d) (groups seen)) (sound : ∀ x, meaning (make x) = realize (groups x))
    (op : K → A) (answer : K → V) (x : Fin u → T → Bool) (k : K) (z : R → Bool) :
    trial M d P row seen cr cs ca op answer make x k z = true ↔
      requests M s (graph d) P (groups seen) realize op answer (groups x) k (meaning z) := by
  unfold trial
  rw [compileWait model grows,joined,sound]
  exact Iff.rfl

theorem locate [BEq T] [LawfulBEq T] (model : Model M s (graph d) P row)
    (grows : Grows (graph d) (groups seen)) (sound : ∀ x, meaning (make x) = realize (groups x))
    (op : K → A) (answer : K → V) (ct : Cover T) (ci : Cover I)
    (base : Fin u → I → T → Bool) (offers : Cover X) (fee : X → Nat) (limit : X → Fin u → Nat) :
    Optimal (fun p => Deploys (fun i => status (groups (base i)))
        (requests M s (graph d) P (groups seen) realize op answer) (fun i => Fin (limit p i))) fee
      (pick offers (fun p => available ct ci a (indices u) base
        (client a b ck (trial M d P row seen cr cs ca op answer make)) (limit p)) fee) :=
  place ct ci a (indices u) offers fee limit base
    (clientExact ct (trialIff model grows sound op answer))

end Koto.Facet
