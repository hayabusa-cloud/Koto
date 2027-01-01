import FacetStage

namespace Koto.Facet
open Braid
variable {Q E S A V : Type}

variable {X T : Type}

def pick (choices : Cover X) (ok : X → Bool) (fee : X → Nat) : Option X :=
  match choices.items.filter ok with
  | [] => none
  | x::xs => some (choose fee x xs)

def Optimal (p : X → Prop) (fee : X → Nat) : Option X → Prop
  | none => ∀ x, ¬p x
  | some x => p x ∧ ∀ y, p y → fee x ≤ fee y

theorem optimal (choices : Cover X) (fee : X → Nat) {ok : X → Bool} {p : X → Prop}
    (spec : ∀ x, ok x = true ↔ p x) : Optimal p fee (pick choices ok fee) := by
  have mem (x : X) : x ∈ choices.items.filter ok ↔ p x := by
    simp only [List.mem_filter,choices.full, true_and,spec]
  unfold pick
  cases h : choices.items.filter ok with
  | nil =>
    intro x hx
    have t := (mem x).mpr hx
    rw [h] at t
    contradiction
  | cons x xs =>
    have l := choice fee x xs
    refine ⟨(mem _).mp (h.symm ▸ l.1),fun y hy => l.2 y ?_⟩
    rw [← h]
    exact (mem y).mpr hy

variable [BEq S] [LawfulBEq S] [BEq V] [LawfulBEq V] [BEq Q] [LawfulBEq Q]
  {M : World S A V} {s : S} {d : Network Q E} {P : Labels E A V}
  {row : Q → S} {seen : Q → T → Bool}

theorem schedule (choices : Cover X) (fee : X → Nat) (ask : X → T → Bool)
    (tokens : Cover T) (states : Cover S) (letters : Cover A) (b : A) (v : V)
    (m : Model M s (graph d) P row) (h : Grows (graph d) (fun q => meaning (seen q))) :
    Optimal (fun x => Contract M s (insert (graph d)
      (waitFor (fun q => meaning (seen q)) (meaning (ask x)))) (attach P b v)) fee
      (pick choices (fun x =>
        accepted tokens seen d (pass M d P row states letters b v) (ask x)) fee) :=
  optimal choices fee fun _ => compileWait m h

end Koto.Facet
