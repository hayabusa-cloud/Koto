import AtlasDirect

/-! When may a bounded publication be hidden behind a small local test?
Quantification over the block is essential. The code for one test need
not be compatible with the code for the next test. -/
namespace Koto.Atlas.Demand
variable {H X W : Type} {n : Nat} {P Q : Demand H}

def Small (n : Nat) (B : Block H) :=
  ∃ xs : List H, xs.length ≤ n ∧ ∀ x, B x → x ∈ xs

def Arity (P : Demand H) (n : Nat) :=
  ∀ B, (∀ C, Sub C B → Small n C → P.holds C) → P.holds B

theorem binary (u : H → X) (hn : 2 ≤ n) : (view u).Arity n := by
  intro B tests x y hx hy
  let C : Block H := fun z => z = x ∨ z = y
  have sub : Sub C B := by rintro z (rfl|rfl) <;> assumption
  have small : Small n C := ⟨[x,y],hn,fun z h => by simpa [C] using h⟩
  exact tests C sub small x y (.inl rfl) (.inr rfl)

theorem Arity.meet (p : P.Arity n) (q : Q.Arity n) : (P.meet Q).Arity n :=
  fun B tests => ⟨p B (fun C s k => (tests C s k).1),q B (fun C s k => (tests C s k).2)⟩

theorem Arity.residual (q : Q.Arity n) (P : Demand H) : (P.residual Q).Arity n :=
  fun _ tests C s p => q C fun D t small =>
    tests D (fun h b => s h (t h b)) small D (fun _ a => a) (P.down t p)

theorem Arity.frames (q : Q.Arity n) (stack : List (Demand H)) :
    (push stack Q).Arity n := by
  induction stack with
  | nil => exact q
  | cons _ _ ih => exact ih.residual _

theorem forget [Nonempty W] (u : H → X) (Q : Demand H) :
    (send u W Q).Le ((view u).residual Q) := by
  rintro B ⟨e,ok⟩ C s same
  by_cases any : ∃ h, C h
  · obtain ⟨h,c⟩ := any
    exact Q.down (fun k b => ⟨s k b,congrArg e (same k h b c)⟩) (ok (e (u h)))
  · exact Q.down (fun k b => (any ⟨k,b⟩).elim) (ok (Classical.choice ‹Nonempty W›))

/-- On any small test the encoder can send the position of the observation
in a covering list. One cannot silently reuse this witness on a larger block. -/
theorem small_send [Nonempty W] (u : H → X) (Q : Demand H)
    {name : Fin n → W} (inj : Function.Injective name) {B : Block H} (small : Small n B) :
    (send u W Q).holds B ↔ ((view u).residual Q).holds B := by
  classical
  refine ⟨forget u Q B,?_⟩
  obtain ⟨xs,len,mem⟩ := small
  let ys := xs.map u
  have bound : ys.length ≤ n := by simpa [ys] using len
  let e := fun x => if h : ys.idxOf x < n then name ⟨_,h⟩ else Classical.choice ‹Nonempty W›
  have lt (h) (b : B h) : ys.idxOf (u h) < ys.length :=
    List.idxOf_lt_length_iff.mpr (List.mem_map.mpr ⟨h,mem h b,rfl⟩)
  intro full
  refine ⟨e,fun w => full _ (fun _ h => h.1) ?_⟩
  intro x y hx hy
  have eq : e (u x) = e (u y) := hx.2.trans hy.2.symm
  have a := lt x hx.1
  have b := lt y hy.1
  simp only [e,dite_eq_left (Nat.lt_of_lt_of_le a bound),dite_eq_left (Nat.lt_of_lt_of_le b bound)] at eq
  have j : ys.idxOf (u x) = ys.idxOf (u y) := congrArg Fin.val (inj eq)
  have same := congrArg (fun i : Fin ys.length => ys[i.val])
    (show (⟨_,a⟩ : Fin ys.length) = ⟨_,b⟩ from Fin.ext j)
  exact (List.getElem_idxOf a).symm.trans (same.trans (List.getElem_idxOf b))

/-- A bounded send can keep the same arity as its continuation exactly
when it is equivalent to revealing the whole view on every block. -/
theorem hide_iff [Nonempty W] (u : H → X) (q : Q.Arity n)
    {name : Fin n → W} (inj : Function.Injective name) :
    (send u W Q).Arity n ↔ send u W Q = (view u).residual Q := by
  constructor
  · intro small
    apply ext
    intro B
    exact ⟨forget u Q B,fun ok => small B fun _ s k =>
      (small_send u Q inj k).mpr (((view u).residual Q).down s ok)⟩
  · intro eq
    rw [eq]
    exact q.residual _

/-- An unbounded hierarchy. Even a single deterministic reply can force
a counterexample larger than the entire alphabet. -/
theorem strict (n : Nat) (positive : 2 ≤ n) :
    ¬(send (id : Fin (n+1) → _) (Fin n) (view id)).Arity n := by
  letI : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  intro localTests
  have eq := (hide_iff id (binary id positive) (name := id) (fun _ _ h => h)).mp localTests
  have global : (send (id : Fin (n+1) → _) (Fin n) (view id)).holds (fun _ => True) := by
    rw [eq]
    exact fun _ _ a => a
  obtain ⟨e,ok⟩ := global
  have inj : Function.Injective e := fun x y h => ok (e y) x y ⟨trivial,h⟩ ⟨trivial,rfl⟩
  have nodup : ((List.finRange (n+1)).map e).Nodup :=
    List.pairwise_map.mpr ((List.nodup_finRange _).imp (fun h g => h (inj g)))
  have le := nodup.length_le_of_subset (l₂ := List.finRange n) (fun {_} _ => List.mem_finRange _)
  simp at le
  omega

end Koto.Atlas.Demand
