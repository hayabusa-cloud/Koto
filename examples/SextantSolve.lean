import SextantWorld

namespace Koto.Sextant.Law

variable {X Q V : Type} {r s n : Nat} [Inhabited Q] [Inhabited V] [DecidableEq V]
  (d : Law X Q V r)

def blank : (n : Nat) → Tree Q V r n
  | 0 => .stop default
  | n+1 => .ask default (fun _ => blank n)

def guess (xs : List X) := ((xs.head?).map d.due).getD default

def seek (ok : List X → Bool) (xs : List X) := d.queries.items.find? fun q =>
  (List.finRange r).all fun j => ok (d.branch xs q j)

/-- Joint synthesis fixes a single question at every shared report,
then allows specialization to the reply. A failed branch rules out the
question even if all the other branches can be settled. -/
def solve : (n : Nat) → List X → Option (Tree Q V r n)
  | 0, xs =>
    if xs.all (fun x => decide (d.guess xs = d.due x)) then some (.stop (d.guess xs)) else none
  | n+1, xs =>
    (d.seek (fun ys => (solve n ys).isSome) xs).map fun q =>
      .ask q fun j => (solve n (d.branch xs q j)).getD (blank n)

variable {d} {xs : List X}

theorem complete : (d.solve n xs).isSome = true ↔ ∃ p : Tree Q V r n, d.Meets xs p := by
  induction n generalizing xs with
  | zero =>
    simp only [solve,List.all_eq_true,decide_eq_true_eq]
    split
    · rename_i k
      exact ⟨fun _ => ⟨_,leaf.mpr k⟩,fun _ => rfl⟩
    rename_i k
    refine ⟨fun e => by contradiction,?_⟩
    rintro ⟨p,h⟩
    cases p with | stop b =>
      apply False.elim
      apply k
      cases xs with
      | nil => simp
      | cons x xs =>
        intro y m
        exact ((leaf.mp h) x List.mem_cons_self).symm.trans ((leaf.mp h) y m)
  | succ n ih =>
    rw [solve]
    cases e : d.seek (fun ys => (d.solve n ys).isSome) xs with
    | none =>
      refine ⟨fun h => by contradiction,?_⟩
      rintro ⟨p,h⟩
      cases p with | ask q k =>
        apply False.elim
        apply List.find?_eq_none.mp e _ (d.queries.full q)
        exact List.all_eq_true.mpr fun j _ => ih.mpr ⟨k j,round.mp h j⟩
    | some q =>
      unfold seek at e
      have k := List.find?_some e
      have step (i : Fin r) := ih.mp (List.all_eq_true.mp k i (List.mem_finRange i))
      exact ⟨fun _ => ⟨.ask q (fun i => Classical.choose (step i)),
        round.mpr fun i => Classical.choose_spec (step i)⟩,fun _ => rfl⟩

theorem sound {p : Tree Q V r n} (e : d.solve n xs = some p) : d.Meets xs p := by
  induction n generalizing xs with
  | zero =>
    simp only [solve,List.all_eq_true,decide_eq_true_eq] at e
    split at e
    · cases e; exact leaf.mpr (by assumption)
    contradiction
  | succ n ih =>
    rw [solve] at e
    cases h : d.seek (fun ys => (d.solve n ys).isSome) xs with
    | none => rw [h] at e; contradiction
    | some q =>
      rw [h] at e
      cases e
      apply round.mpr
      intro j
      unfold seek at h
      have k := List.find?_some h
      have y := List.all_eq_true.mp k _ (List.mem_finRange j)
      change (d.solve n (d.branch xs q j)).isSome = true at y
      cases t : d.solve n (d.branch xs q j) with
      | none => rw [t] at y; contradiction
      | some p => exact ih t

end Koto.Sextant.Law
