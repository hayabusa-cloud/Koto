import FacetService

namespace Koto.Facet
open Braid
variable {Q E S A V : Type}

variable {U : Type} {u n m cap : Nat} {T R K I X : Type}
  {a : Layout T n} {b : Layout R m} {ck : Cover K}

/-- Coordinates are packed in the order of a supplied cover. A
duplicate coordinate has no influence on decoding a valid word. -/
def packCover [BEq U] [LawfulBEq U] (c : Cover U) : Layout U (2^c.items.length) where
  pack f := (layout c.items.length).pack fun i => f (c.items.get i)
  unpack w t := (layout c.items.length).unpack w
    ⟨c.items.idxOf t,List.idxOf_lt_length_iff.mpr (c.full t)⟩
  restore f := by
    funext t
    rw [(layout _).restore]
    simp [List.get_eq_getElem,List.getElem_idxOf]

theorem selected (offers : Cover X) (ok : X → Bool) (fee : X → Nat) {p : X}
    (h : pick offers ok fee = some p) : ok p = true := by
  have o := optimal offers fee (ok:=ok) (p:=fun x => ok x = true) (fun _ => Iff.rfl)
  rw [h] at o
  exact o.1

variable [BEq T] [LawfulBEq T] [BEq Q] [LawfulBEq Q] [BEq S] [LawfulBEq S]
  [BEq V] [LawfulBEq V] {M : World S A V} {d : Network Q E} {s : S}
  {P : Labels E A V} {row : Q → S} {seen : Q → R → Bool}
  {ct : Cover T} {ci : Cover I} {cr : Cover R} {cs : Cover S} {ca : Cover A}
  {realize : (Fin u → Bag T) → Bag R} {make : (Fin u → T → Bool) → R → Bool}
  {op : K → A} {answer : K → V} {base : Fin u → I → T → Bool}
  {offers : Cover X} {fee : X → Nat} {limit : X → Fin u → Nat} {p : X}

/-- For every winning offer, produce a wire function at each site
and a selected page for every possible question. -/
theorem derive (model : Model M s (graph d) P row)
    (grows : Grows (graph d) (groups seen)) (sound : ∀ x, meaning (make x) = realize (groups x))
    (winner : pick offers (fun p => available ct ci a (indices u) base
        (client a b ck (trial M d P row seen cr cs ca op answer make)) (limit p)) fee = some p)
    (bus : Wires I (limit p) cap) (x : Fin u → T → Bool) (k : K) (z : R → Bool) :
    let test := trial M d P row seen cr cs ca op answer make
    let send := routes ct ci a base (client a b ck test) (limit p) (selected offers (fun q => available ct ci a (indices u) base
      (client a b ck (trial M d P row seen cr cs ca op answer make)) (limit q)) fee winner)
    let tab := page a ct bus send (fun y _ => test y k z) ()
    let r := Braid.read tab (address ct bus send x)
    r.1 ≠ none ∧ r.2 = 1 ∧ (r.1 = some true ↔
      Contract M s (insert (graph d)
        (waitFor (groups seen) (add (realize (groups x)) (meaning z))))
          (attach P (op k) (answer k))) := by
  have e := trialIff (cr:=cr) (cs:=cs) (ca:=ca) model grows sound op answer
  have ok : available ct ci a (indices u) base
      (client a b ck (trial M d P row seen cr cs ca op answer make)) (limit p) = true :=
    selected offers (fun q => available ct ci a (indices u) base
      (client a b ck (trial M d P row seen cr cs ca op answer make)) (limit q)) fee winner
  have r := service e ok bus x k z
  refine ⟨?_,?_,r.2⟩
  · simp only [r.1,ne_eq,reduceCtorEq,not_false_eq_true]
  rw [r.1]

end Koto.Facet
