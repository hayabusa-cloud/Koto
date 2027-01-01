import PilotSearch

/-! Compute the exact worst bill. The comparison includes original
controllers using arbitrary state types and orders of prior private moves. -/
namespace Koto.Pilot
open Mosaic
variable {S H : Type} {n k : Nat}

theorem Can.weaken {b : Block S n} {P : S → Prop} {home : Fin k} {G F : Goal k}
    (h : Can b P home G) (le : ∀ ms, G ms → F ms) : Can b P home F := by
  induction h generalizing F with
  | done a => exact .done (le _ a)
  | node o a d _ ih =>
    exact .node o (le _ a) d fun x y e => ih x y e (fun _ p => le _ p)

variable {xs : List Nat} {home d : Fin k} {pick : Pick k}
  {f : Move Nat n} {b : Block Nat n} {v : Bool} {fee : Price k} {t c : Nat}

theorem priceFloor (mono : Rising fee) (r : Reduced b (here xs))
    (ok : Can b (here xs) home (within fee t home c)) :
    (solve fee b t home xs).cost ≤ c := by
  induction b generalizing xs home t c with
  | nil => exact Nat.zero_le _
  | cons f b ih =>
    cases ok with
    | node o _ law more =>
      apply Nat.le_trans (option o.dest)
      apply peak_le.mpr
      rintro ⟨d,v⟩ _
      let ys := after f xs o.dest d v
      by_cases e : ys = []
      · have no : after f xs o.dest d v = [] := e
        simp [quote,no]
      have m : ∃ q, following f (here xs) o.dest d v q := by
        obtain ⟨q,a⟩ := List.exists_mem_of_ne_nil ys e
        exact ⟨q,arrival.mp a⟩
      have cont := more d v m
      let w := mark home d v (o.size d)
      have limit : fee t home w ≤ c := by
        simpa [within,bill,w] using now cont
      have suffix : Can b (here ys) d (within fee (t+1) d (c - fee t home w)) := by
        rw [show here ys = following f (here xs) o.dest d v from exactImage]
        apply cont.weaken
        intro ms h
        change fee t home w + bill fee (t+1) d ms ≤ c at h
        unfold within
        omega
      have cost : (solve fee b (t+1) d ys).cost ≤ c - fee t home w := ih (continuation r) suffix
      have cap : width home d (pool xs o.dest d).length ≤ width home d (o.size d) := by
        by_cases z : home = d
        · simp [width,z]
        simpa [width,z] using mandatory r law z
      have pay : fee t home (mark home d v (pool xs o.dest d).length) ≤ fee t home w :=
        mono _ _ _ _ _ _ cap
      have total : fee t home (mark home d v (pool xs o.dest d).length) +
          (solve fee b (t+1) d ys).cost ≤ c := by omega
      have ne : after f xs o.dest d v ≠ [] := e
      simpa [quote,ne] using total

theorem feasible (fee : Price k) (b : Block Nat n) (t : Nat) (home : Fin k) (xs : List Nat) :
    Can b (here xs) home (within fee t home (solve fee b t home xs).cost) := by
  induction b generalizing t home xs with
  | nil => exact .done (Nat.zero_le _)
  | cons f b ih =>
    rw [solve]
    obtain ⟨pick,z⟩ := witness home xs (propose fee t home f xs (solve fee b (t+1)))
    rw [z]
    refine .node (issue xs pick) (Nat.zero_le _) (issueLegal _ _ _ _) ?_
    intro d v ex
    let ys := after f xs pick d v
    have eq : here ys = following f (here xs) (issue xs pick).dest d v := exactImage
    rw [← eq] at ex ⊢
    have a : ys ≠ [] := by
      obtain ⟨q,h⟩ := ex
      exact List.ne_nil_of_mem h
    have bound := charged (fee:=fee) (t:=t) (home:=home) (tail:=solve fee b (t+1)) a
    apply (ih (t+1) d ys).weaken
    intro ms h
    exact Nat.le_trans (Nat.add_le_add_left h _) bound

theorem optimum (mono : Rising fee) (r : Reduced b (here xs)) :
    Can b (here xs) home (within fee t home c) ↔ (solve fee b t home xs).cost ≤ c := by
  refine ⟨priceFloor mono r,fun h => ?_⟩
  exact (feasible fee b t home xs).weaken fun _ p => Nat.le_trans p h

theorem original [BEq S] [LawfulBEq S] (mono : Rising fee) (a : Block S n) (s : S) :
    Can a (fun q => q ∈ [s]) home (within fee t home c) ↔
      (solve fee (installed a [s]) t home [0]).cost ≤ c := by
  rw [← transparent,initial]
  apply optimum mono
  rw [show here [0] = labels a [s] from (initial a s).symm]
  exact reduced a [s]

end Koto.Pilot
