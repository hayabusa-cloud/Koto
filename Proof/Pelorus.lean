import Proof.Parallax

/-! Restrict a forward-closed input to an observation, then close it
under hidden transitions. Targets union conditional constant masks. -/
namespace Koto.Pelorus

variable {X J : Type} {r : X → X → Prop} {p : X → Prop}

structure Order (r : X → X → Prop) : Prop where
  stay : ∀ x, r x x
  join : ∀ {x y z}, r x y → r y z → r x z

def Up (r : X → X → Prop) (u : X → Prop) := ∀ x y, u x → r x y → u y

def step (r : X → X → Prop) (p u : X → Prop) (y : X) :=
  ∃ x, u x ∧ p x ∧ r x y

theorem stable (o : Order r) (p u : X → Prop) : Up r (step r p u) := by
  rintro _ _ ⟨x,h,hp,e⟩ d
  exact ⟨x,h,hp,o.join e d⟩

theorem decreases {u : X → Prop} (h : Up r u) (p : X → Prop) (y : X) :
    step r p u y → u y := fun ⟨x,hx,_,e⟩ => h x y hx e

def Mutual (r : X → X → Prop) (x y : X) := r x y ∧ r y x

structure Basis (r : X → X → Prop) (p : X → Prop) (xs : List X) : Prop where
  valid : ∀ x ∈ xs, p x
  cover : ∀ x, p x → ∃ y ∈ xs, Mutual r x y
  unique : xs.Pairwise fun x y => ¬ Mutual r x y

def pick (r : X → X → Prop) [DecidableRel r] (p : X → Prop) [DecidablePred p] :
    List X → List X
  | [] => []
  | x::xs =>
    let ys := pick r p xs
    if p x ∧ ¬ ys.any (fun y => decide (r x y ∧ r y x)) = true then x::ys else ys

variable [DecidableRel r] [DecidablePred p]

theorem basis (o : Order r) (xs : List X) (full : ∀ x, x ∈ xs) : Basis r p (pick r p xs) := by
  suffices aux : ∀ vs : List X, let ys := pick r p vs
      (∀ x ∈ ys, p x) ∧ (∀ x ∈ vs, p x → ∃ y ∈ ys, Mutual r x y) ∧
      ys.Pairwise (fun x y => ¬ Mutual r x y) by
    obtain ⟨a,b,c⟩ := aux xs
    exact ⟨a,fun x => b x (full x),c⟩
  intro vs
  induction vs with
  | nil => simp [pick]
  | cons a as ih =>
    obtain ⟨good,cover,unique⟩ := ih
    simp only [pick,List.any_eq_true,decide_eq_true_eq]
    split
    · rename_i h
      refine ⟨?_,?_,List.pairwise_cons.mpr ⟨fun y hy e => h.2 ⟨y,hy,e⟩,unique⟩⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | m
        · exact h.1
        · exact good x m
      · intro x hx hp
        rcases List.mem_cons.mp hx with rfl | m
        · exact ⟨x,List.mem_cons_self,o.stay _,o.stay _⟩
        obtain ⟨y,hy,e⟩ := cover x m hp
        exact ⟨y,List.mem_cons_of_mem _ hy,e⟩
    · rename_i h
      refine ⟨good,?_,unique⟩
      intro x hx hp
      rcases List.mem_cons.mp hx with rfl | m
      · exact Classical.byContradiction fun no => h ⟨hp,no⟩
      · exact cover _ m hp

omit [DecidableRel r] [DecidablePred p] in
theorem expansion (o : Order r) {xs : List X} (b : Basis r p xs)
    {u : X → Prop} (h : Up r u) (y : X) :
    step r p u y ↔ ∃ x ∈ xs, u x ∧ r x y := by
  constructor
  · rintro ⟨x,m,hp,e⟩
    obtain ⟨a,ha,l,k⟩ := b.cover x hp
    exact ⟨a,ha,h x a m l,o.join k e⟩
  · rintro ⟨x,m,hx,e⟩
    exact ⟨x,hx,b.valid x m,e⟩

/-- Even arbitrary guards are allowed. Every enabled row adds
a fixed set to the initially empty result. -/
def Correct (r : X → X → Prop) (p : X → Prop)
    (guard : J → (X → Prop) → Prop) (row : J → X → Prop) :=
  ∀ u, Up r u → ∀ y, step r p u y ↔ ∃ j, guard j u ∧ row j y

omit [DecidableRel r] [DecidablePred p] in
theorem diagonal (o : Order r) {guard : J → (X → Prop) → Prop} {row : J → X → Prop}
    (ok : Correct r p guard row) :
    ∃ code : {x // p x} → J, ∀ x y, code x = code y → Mutual r x.val y.val := by
  have principal (x : X) : Up r (r x) := fun _ _ => o.join
  have witness (x : {x // p x}) : ∃ j, guard j (r x.val) ∧ row j x.val :=
    (ok _ (principal x.val) _).mp ⟨_,o.stay _,x.property,o.stay _⟩
  let code := fun x => (witness x).choose
  have side (x y : {x // p x}) (e : code x = code y) : r x.val y.val := by
    have hit : row (code x) y.val := e.symm ▸ (witness y).choose_spec.2
    obtain ⟨_,h,_,k⟩ := (ok _ (principal x.val) _).mpr
      ⟨_,(witness x).choose_spec.1,hit⟩
    exact o.join h k
  exact ⟨code,fun x y e => ⟨side x y e,side y x e.symm⟩⟩

omit [DecidableRel r] [DecidablePred p] in
theorem minimum (o : Order r) {xs : List X} (b : Basis r p xs)
    {guard : J → (X → Prop) → Prop} {row : J → X → Prop}
    (ok : Correct r p guard row) (slots : List J) (full : ∀ j, j ∈ slots) :
    xs.length ≤ slots.length := by
  obtain ⟨code,h⟩ := diagonal o ok
  let loc (i : Fin xs.length) : {x // p x} :=
    ⟨xs[i.val],b.valid _ (List.getElem_mem _)⟩
  let tag := fun i => code (loc i)
  have diff (i j : Fin xs.length) (lt : i.val < j.val) : tag i ≠ tag j :=
    fun e => List.pairwise_iff_getElem.mp b.unique _ _ i.isLt j.isLt lt (h _ _ e)
  have nd : ((List.finRange xs.length).map tag).Nodup := by
    apply (List.nodup_finRange _).map
    intro i j ne eq
    have n := mt Fin.ext ne
    rcases Nat.lt_or_gt_of_ne n with lt | gt
    · exact diff i j lt eq
    · exact diff j i gt eq.symm
  simpa using nd.length_le_of_subset (l₂:=slots) (fun j _ => full j)

namespace Word

open Koto.Parallax.Word (mask member)
variable {w : Nat} {r : Fin w → Fin w → Prop} {p : Fin w → Prop}
  [DecidableRel r] [DecidablePred p]

def view (v : BitVec w) (i : Fin w) := v[i.val] = true

instance (v : BitVec w) : DecidablePred (view v) := fun i =>
  inferInstanceAs (Decidable (v[i.val] = true))

structure Row (w : Nat) where
  input : Fin w
  output : BitVec w

def cone (r : Fin w → Fin w → Prop) [DecidableRel r] (x : Fin w) :=
  mask ((List.finRange w).filter fun y => decide (r x y))

theorem cone_spec (x y : Fin w) : view (cone r x) y ↔ r x y := by
  simp [view,cone,member]

def emit (r : Fin w → Fin w → Prop) [DecidableRel r]
    (p : Fin w → Prop) [DecidablePred p] :=
  (pick r p (List.finRange w)).map (fun x => Row.mk x (cone r x))

def eval (v : BitVec w) : List (Row w) → BitVec w
  | [] => 0
  | a::as => if v[a.input.val] then a.output ||| eval v as else eval v as

def cost (v : BitVec w) : List (Row w) → Nat
  | [] => 0
  | a::as => (if v[a.input.val] then 2 else 1) + cost v as

theorem eval_spec (v : BitVec w) (xs : List (Fin w)) (y : Fin w) :
    view (eval v (xs.map fun x => Row.mk x (cone r x))) y ↔
      ∃ x ∈ xs, view v x ∧ r x y := by
  induction xs with
  | nil => simp [view,eval]
  | cons a as ih =>
    simp only [List.map_cons,eval]
    cases ha : v[a.val] <;>
      simp [view,member,cone,ha] at ih ⊢ <;> grind

theorem correct (o : Order r) (v : BitVec w) (h : Up r (view v)) :
    view (eval v (emit r p)) = step r p (view v) := by
  funext y
  apply propext
  rw [expansion o (basis (p:=p) o (List.finRange w) (by simp)) h]
  exact eval_spec v _ y

theorem fewest (o : Order r) {guard : J → (Fin w → Prop) → Prop} {row : J → Fin w → Prop}
    (ok : Correct r p guard row) (slots : List J) (full : ∀ j, j ∈ slots) :
    (emit r p).length ≤ slots.length := by
  rw [emit,List.length_map]
  exact minimum o (basis o _ (by simp)) ok slots full

def direct (r : Fin w → Fin w → Prop) [DecidableRel r]
    (p : Fin w → Prop) [DecidablePred p] (u : Fin w → Prop) [DecidablePred u] :=
  let xs := pick r p (List.finRange w)
  xs.length + (xs.filter fun x => decide (u x)).length

theorem exact_cost (v : BitVec w) :
    cost v (emit r p) = direct r p (view v) := by
  unfold emit direct
  induction pick r p (List.finRange w) with
  | nil => rfl
  | cons a as ih =>
    cases ha : v[a.val] <;> simp [cost,view,ha] at ih ⊢ <;> omega

variable {A : Type} (test : A → Fin w → Prop) [∀ a, DecidablePred (test a)]

def compile (r : Fin w → Fin w → Prop) [DecidableRel r] (xs : List A) :=
  xs.map fun a => emit r (test a)

def execute (v : BitVec w) : List (List (Row w)) → BitVec w × Nat
  | [] => (v,0)
  | op::ops =>
    let next := execute (eval v op) ops
    (next.1,cost v op + next.2)

def run (r : Fin w → Fin w → Prop) (u : Fin w → Prop) : List A → Fin w → Prop
  | [] => u
  | a::as => run r (step r (test a) u) as

def charge (r : Fin w → Fin w → Prop) [DecidableRel r]
    (u : Fin w → Prop) [DecidablePred u] : List A → Nat
  | [] => 0
  | a::as =>
    letI : DecidablePred (step r (test a) u) := fun y =>
      inferInstanceAs (Decidable (∃ x, u x ∧ test a x ∧ r x y))
    direct r (test a) u + charge r (step r (test a) u) as

theorem specialize (o : Order r) (v : BitVec w) (h : Up r (view v)) (xs : List A) :
    let result := execute v (compile test r xs)
    view result.1 = run test r (view v) xs ∧ result.2 = charge test r (view v) xs := by
  induction xs generalizing v with
  | nil => exact ⟨rfl,rfl⟩
  | cons a as ih =>
    have eq := correct (p:=test a) o v h
    obtain ⟨val,work⟩ := ih (eval v (emit r (test a))) (by rw [eq]; exact stable o _ _)
    simp only [compile,List.map_cons,execute,run,charge,exact_cost] at *
    rw [val,eq,work]
    refine ⟨rfl,congrArg (_ + ·) ?_⟩
    have aux (x y : Fin w → Prop) [dx : DecidablePred x] [dy : DecidablePred y]
        (e : x = y) : charge test r x as = charge test r y as := by
      subst y
      rw [Subsingleton.elim dx dy]
    letI : DecidablePred (step r (test a) (view v)) := fun y =>
      inferInstanceAs (Decidable (∃ x, view v x ∧ test a x ∧ r x y))
    exact aux _ _ eq

end Word
end Koto.Pelorus
