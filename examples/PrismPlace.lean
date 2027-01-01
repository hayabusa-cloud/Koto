import PrismExact

/-! Online placement. Bid for execution at each branch before observing
the answer. Charge movement and the local or remote query jointly. -/
namespace Koto.Prism

open Lookout

variable {E Y Z : Type} {p : Order E} {w v u : World E} {i j : E}
    {f : World E → Y} {xs : List E}

variable {D : Type} {feed : Feed E} {g : Context E} {n : Nat} {t : Script E Y}
    {log : Log E} {y : Y}

abbrev Plan (D : Type) := List Bool → D
abbrev Tariff (D E : Type) := D → D → E → Nat

def following (a : Plan D) (b : Bool) : Plan D := fun xs => a (b::xs)

def atSite (d : D) (l r : Plan D) : Plan D
  | [] => d
  | true::s => l s
  | false::s => r s

def bill (fee : Tariff D E) (home : D) (policy : Plan D) : Log E → Nat
  | [] => 0
  | (i,b)::rest => fee home (policy []) i + bill fee (policy []) (following policy b) rest

def worst (fee : Tariff D E) : Script E Y → D → Plan D → Nat
  | .ret _, _, _ => 0
  | .probe i l r,home,a =>
    fee home (a []) i + max (worst fee l (a []) (following a true))
                             (worst fee r (a []) (following a false))

/-- A finite site menu in any tie order. -/
def place (fee : Tariff D E) (first : D) (sites : List D) : Script E Y → D → Plan D
  | .ret _, home => fun _ => home
  | .probe i l r, home =>
    let left := place fee first sites l
    let right := place fee first sites r
    let score d := fee home d i + max (worst fee l d (left d)) (worst fee r d (right d))
    let d := chooseSite score first sites
    atSite d (left d) (right d)

theorem optimal (fee : Tariff D E) (first : D) (sites : List D) (full : ∀ d, d ∈ first::sites)
    (t : Script E Y) (home : D) (other : Plan D) :
    worst fee t home (place fee first sites t home) ≤ worst fee t home other := by
  induction t generalizing home other with
  | ret => exact Nat.le_refl _
  | probe i l r a b =>
    let left := place fee first sites l
    let right := place fee first sites r
    let score d := fee home d i + max (worst fee l d (left d)) (worst fee r d (right d))
    apply Nat.le_trans ((choice score first sites).2 (other []) (full _))
    exact Nat.add_le_add_left (Nat.max_le.mpr
      ⟨Nat.le_trans (a _ _) (Nat.le_max_left _ _), Nat.le_trans (b _ _) (Nat.le_max_right _ _)⟩) _

theorem Walk.bound (r : Walk feed n t log y) (fee : Tariff D E) (home : D) (a : Plan D) :
    bill fee home a log ≤ worst fee t home a := by
  induction r generalizing home a with
  | ret => exact Nat.le_refl _
  | yes _ _ ih =>
    exact Nat.add_le_add_left (Nat.le_trans (ih _ _) (Nat.le_max_left _ _)) _
  | no _ _ ih =>
    exact Nat.add_le_add_left (Nat.le_trans (ih _ _) (Nat.le_max_right _ _)) _

theorem heavy (fee : Tariff D E) (home : D) (a : Plan D) (t : Script E Y) (n : Nat) :
    ∃ feed log y, Walk feed n t log y ∧ bill fee home a log = worst fee t home a := by
  induction t generalizing home a n with
  | ret z => exact ⟨fun _ _ => false,[],z,.ret,rfl⟩
  | probe i l r left right =>
    by_cases e : worst fee r (a []) (following a false) ≤ worst fee l (a []) (following a true)
    · obtain ⟨raw,xs,z,k,h⟩ := left (a []) (following a true) (n+1)
      exact ⟨_,_,z,.yes (by simp [overrideAt]) (k.after (Nat.lt_succ_self n) true),
        by rw [bill,worst,h,Nat.max_eq_left e]⟩
    · obtain ⟨raw,xs,z,k,h⟩ := right (a []) (following a false) (n+1)
      exact ⟨_,_,z,.no (by simp [overrideAt]) (k.after (Nat.lt_succ_self n) false),
        by rw [bill,worst,h,Nat.max_eq_right (Nat.le_of_not_ge e)]⟩

def Fixed (w : World E) (feed : Feed E) := ∀ n i, feed n i = true ↔ w i

theorem Walk.freeze (r : Walk feed n t log y) (e : Records w log)
    {fixed : Feed E} (h : Fixed w fixed) : Walk fixed n t log y := by
  induction r with
  | ret => exact .ret
  | yes _ _ ih =>
    exact .yes ((h _ _).mpr ((e _ _ List.mem_cons_self).mpr rfl))
      (ih fun _ _ m => e _ _ (List.mem_cons_of_mem _ m))
  | no _ _ ih =>
    refine .no (Bool.eq_false_iff.mpr ?_) (ih fun _ _ m => e _ _ (List.mem_cons_of_mem _ m))
    intro b
    exact Bool.false_ne_true ((e _ _ List.mem_cons_self).mp ((h _ _).mp b))

variable [DecidableRel p.rel]

theorem exactWorst (d : Direct p g t) (s : Sound p g) (fee : Tariff D E)
    (home : D) (a : Plan D) (n : Nat) :
    ∃ w raw log y, p.Cut w ∧ g.Fits w ∧ Fixed w raw ∧ Walk raw n t log y ∧
      bill fee home a log = worst fee t home a := by
  classical
  obtain ⟨raw,xs,z,k,h⟩ := heavy fee home a t n
  obtain ⟨u,c,fits,e⟩ := d.robust s n raw xs z k
  let fixed : Feed E := fun _ i => decide (u i)
  have b : Fixed u fixed := fun _ _ => by simp [fixed]
  exact ⟨u,fixed,xs,z,c,fits,b,k.freeze e b,h⟩

/-- Even a competitor charged only on its worst *static* cut cannot beat
the generated policy's worst moving execution for this residual script. -/
theorem minimax (fee : Tariff D E) (first : D) (sites : List D) (full : ∀ d, d ∈ first::sites)
    (home : D) (other : Plan D) (source : Script E Y)
    (r : Walk feed n (stage p (initial E) source) log y) :
    let code := stage p (initial E) source
    ∃ w raw xs z, p.Cut w ∧ Fixed w raw ∧ Walk raw n code xs z ∧
      bill fee home (place fee first sites code home) log ≤ bill fee home other xs := by
  obtain ⟨w,raw,xs,z,c,_,h,k,e⟩ :=
    exactWorst (emitted p (initial E) source) (emptySound p) fee home other n
  exact ⟨w,raw,xs,z,c,h,k,Nat.le_trans (r.bound fee _ _)
    (Nat.le_trans (optimal fee first sites full _ home other) (Nat.le_of_eq e.symm))⟩

end Koto.Prism
