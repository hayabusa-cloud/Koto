import FacetInstall

namespace Koto.Facet
open Braid
variable {Q E S A V : Type}

variable {u n m cap : Nat} {T I K R : Type} [BEq T] [LawfulBEq T]
  {ct : Cover T} {ci : Cover I} {a : Layout T n} {b : Layout R m} {ck : Cover K}
  {base : Fin u → I → T → Bool} {limit : Fin u → Nat} {tests : Fin u → Probe T}

abbrev Wires (I : Type) (limit : Fin u → Nat) (cap : Nat) :=
  Bus (fun i => I ⊕ Fin (limit i)) cap

def routes (ct : Cover T) (ci : Cover I) (a : Layout T n) (base : Fin u → I → T → Bool)
    (tests : Fin u → Probe T) (limit : Fin u → Nat)
    (ok : available ct ci a (indices u) base tests limit = true) :=
  fun i => packetCode a (base i) ((provision ct ci a (base i) (tests i) (limit i)).get
    (every.mp ok i))

theorem assembly {view : (Fin u → Bag T) → V}
    (e : ∀ i, Exact (tests i) (localView view i))
    (ok : available ct ci a (indices u) base tests limit = true) :
    Joint (fun i => status (groups (routes ct ci a base tests limit ok i))) view := by
  apply (locality (indices u)).mpr
  intro i
  exact provisioned (e i) (Option.some_get (every.mp ok i)).symm

theorem service {test : (Fin u → T → Bool) → K → (R → Bool) → Bool}
    {v : (Fin u → Bag T) → K → Bag R → Prop}
    (e : ∀ x k z, test x k z = true ↔ v (groups x) k (meaning z))
    (ok : available ct ci a (indices u) base (client a b ck test) limit = true)
    (bus : Wires I limit cap) (x : Fin u → T → Bool) (k : K) (z : R → Bool) :
    let send := routes ct ci a base (client a b ck test) limit ok
    let tab := page a ct bus send (fun p _ => test p k z) ()
    let r := Braid.read tab (address ct bus send x)
    r = (some (test x k z),1) ∧ (r.1 = some true ↔ v (groups x) k (meaning z)) := by
  classical
  let view := fun p => fun _ : Unit => decide (v p k (meaning z))
  have joint := assembly (clientExact ct e) ok
  obtain ⟨f,h⟩ := joint
  let send := routes ct ci a base (client a b ck test) limit ok
  have localCode : Joint (fun i => status (groups (send i))) view := by
    refine ⟨fun t (_ : Unit) => decide (f t k (meaning z)),fun p => ?_⟩
    exact congrArg (fun u => fun _ : Unit => decide (u k (meaning z))) (h p)
  have spec (p : Fin u → T → Bool) (_ : Unit) : test p k z = view (groups p) () := by
    apply Bool.eq_iff_iff.mpr
    unfold view
    rw [e]
    exact decide_eq_true_iff.symm
  have r := installed (a:=a) (ct:=ct) (bus:=bus) (act:=fun p _ => test p k z)
    localCode spec x ()
  rw [← spec x ()] at r
  refine ⟨r,?_⟩
  change (Braid.read _ _).1 = some true ↔ _
  rw [r]
  simp only [Option.some.injEq,e]

end Koto.Facet
