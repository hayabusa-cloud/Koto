import SoundingPlan

namespace Koto.Sounding
open Facet Braid
variable {A E C X Q R U : Type} {u t cap n : Nat} {H : Fin u → Type}
  {bus : Bus H cap} {cs : Cover C} {g : Game X Q R} {d : Device X Q R}

abbrev Rows (u t : Nat) := Reach.Row u t

def readRows (a : Cut C (Rows u t) X) : Cut C (Inputs (Fin u) (Fin t)) X :=
  fun c b x => ∃ s, a c s x ∧ Reach.rowAt s = b

variable [BEq C] [BEq R] {rows : List (Entry C (Rows u t) X)}
  {p : Fin t → Fin cap}

def columns (d : Device X Q R) (n : Nat) (rows : List (Entry C (Rows u t) X))
    (cs : Cover C) (bus : Bus H cap) :=
  (assignments (indices cap) t).items.find? fun p =>
    check d n rows cs (indices cap) (Reach.slot bus p)

variable [LawfulBEq C] [LawfulBEq R]

theorem wire (h : Implements d g) :
    check d n rows cs (indices cap) (Reach.slot bus p) = true ↔
      Installed g n (readRows (tableCut rows)) (Reach.words (Reach.transmit bus p)) := by
  rw [checked h,install]
  exact changeView (convert:=Reach.rowAt) (fun _ _ _ => Iff.rfl) (fun _ _ => Reach.slotIff)

theorem allCodes [Nonempty Q] (h : Implements d g) :
    (columns d n rows cs bus).isSome = true ↔ Within g n (readRows (tableCut rows)) H := by
  constructor
  · intro k
    obtain ⟨q,l⟩ := Option.isSome_iff_exists.mp k
    have ok := List.find?_some l
    exact ⟨Reach.transmit bus q,fun _ _ _ => report,(wire h).mp ok⟩
  intro w
  obtain ⟨marks,k,b⟩ := budget.mp w
  obtain ⟨q,e⟩ := Reach.allSupports bus marks
  have ok : check d n rows cs (indices cap) (Reach.slot bus q) = true := by
    rw [wire h,e,install,handoff]
    exact encode k b
  cases l : columns d n rows cs bus with
  | some _ => rfl
  | none =>
    have no := List.find?_eq_none.mp l q ((assignments (indices cap) t).full _)
    simp [ok] at no

variable [BEq A] [LawfulBEq A] {source : Network A E}
  {take : A → Option (Entry C (Rows u t) X)}

theorem synthesis [Nonempty Q] (h : Implements d g) :
    (columns d n (enumerate source take) cs bus).isSome = true ↔
      Allocated H (edges g n (readRows (relation source take))) := by
  rw [allCodes h,computed,budget]

theorem minimum [Nonempty Q] {dev : U → Device X Q R} {game : U → Game X Q R}
    (ok : ∀ i, Implements (dev i) (game i)) (menu : Cover U) (fee limit : U → Nat)
    (bits : U → Fin u → Type) (size : U → Nat) (buses : ∀ i, Bus (bits i) (size i))
    (observe : U → A → Option (Entry C (Rows u t) X)) :
    Optimal (fun i => Within (game i) (limit i) (readRows (relation source (observe i))) (bits i))
      fee (pick menu (fun i => (columns (dev i) (limit i)
        (enumerate source (observe i)) cs (buses i)).isSome) fee) := by
  apply optimal
  intro i
  rw [allCodes (ok i),computed]

theorem chosen (h : Implements d g)
    (ok : columns d n (enumerate source take) cs bus = some p) {a : A} {c s x}
    (l : Live (graph source) a) (e : take a = some ⟨c,s,x⟩) :
    let f := Reach.slot bus p
    let code := program d n (enumerate source take) f c (f s)
    Fits n code ∧ Safe g code x := by
  have k := List.find?_some ok
  exact active h k l e

end Koto.Sounding
