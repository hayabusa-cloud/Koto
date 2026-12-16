import Proof.PortMessage

/-! Reuse the same receiver table for outstanding and fresh messages.
    The receiver does not observe which encoding was used. -/
namespace Overlap
open Koto.Port.Cut.Handoff

structure Pending (k : Nat) (O : Type) where
  code : O → Fin k
  known : O → List Nat
  target : O → List Nat

inductive Row (k : Nat) (O X : Type)
  | mark (i : Fin k)
  | old (o : O)
  | fresh (x : X)
  deriving DecidableEq

variable {k m : Nat} {O X : Type} (p : Pending k O) (v : Views X)

/-- Only outstanding rows must still decode as before. The k old
    symbol names retain their numbering, even when unused. -/
def Extends (m : Nat) (f : X → Nat) :=
  k ≤ m ∧ v.Fits m f ∧
  (∀ a b, p.known a = p.known b → p.code a = p.code b → p.target a = p.target b) ∧
  ∀ a x, p.known a = v.known x → (p.code a).val = f x → p.target a = v.target x

/-- A single extra receiver state distinguishes all the old symbol names.
    The synthetic tests are never sent. -/
def joint : Views (Row k O X) where
  stored
    | .mark i => [0,i.val]
    | .old o => [0,(p.code o).val]
    | .fresh x => 1 :: v.stored x
  known
    | .mark _ => []
    | .old o => 0 :: p.known o
    | .fresh x => 0 :: v.known x
  target
    | .mark i => [i.val]
    | .old o => p.target o
    | .fresh x => v.target x

def install (f : X → Nat) : Row k O X → Nat
  | .mark i => i.val
  | .old o => (p.code o).val
  | .fresh x => f x

theorem install_iff (f : X → Nat) : (joint p v).Fits m (install p f) ↔ Extends p v m f := by
  constructor
  · rintro ⟨fit,locality,answers⟩
    refine ⟨?_,⟨fun x => fit (.fresh x),?_,?_⟩,?_,?_⟩
    · apply Nat.le_of_not_lt
      intro h
      exact Nat.lt_irrefl m (fit (.mark ⟨m,h⟩))
    · intro x y h
      exact locality (.fresh x) (.fresh y) (congrArg (1 :: ·) h)
    · exact fun x y h => answers (.fresh x) (.fresh y) (congrArg (0 :: ·) h)
    · intro a b h eq
      exact answers (.old a) (.old b) (congrArg (0 :: ·) h) (congrArg Fin.val eq)
    · exact fun a x h => answers (.old a) (.fresh x) (congrArg (0 :: ·) h)
  · rintro ⟨budget,⟨fit,locality,decode⟩,pending,cross⟩
    refine ⟨?_,?_,?_⟩
    · rintro (i|a|x)
      · exact Nat.lt_of_lt_of_le i.isLt budget
      · exact Nat.lt_of_lt_of_le (p.code a).isLt budget
      · exact fit x
    · rintro (i|a|x) (j|b|y) <;> simp [joint,install] <;> grind
    · rintro (i|a|x) (j|b|y) <;> simp [joint,install,← Fin.ext_iff] <;> grind

private def exchange (a b x : Nat) := if x = a then b else if x = b then a else x

/-- Fix names in order. At step i, neither the desired i nor the current
    name for i can be a name already fixed. -/
def rename (code : Nat → Nat) : Nat → Nat → Nat
  | 0 => id
  | n+1 => let r := rename code n
           let current := r (code n)
           fun x => exchange current n (r x)

/-- An injective renaming within the budget recovers any k distinct old names. -/
theorem aligned (code : Nat → Nat)
    (fit : ∀ i < k, code i < m)
    (unique : ∀ i < k, ∀ j < k, code i = code j → i = j) :
    (∀ x < m, rename code k x < m) ∧
    (∀ x y, rename code k x = rename code k y → x = y) ∧
    ∀ i < k, rename code k (code i) = i := by
  induction k with
  | zero => simp [rename]
  | succ k ih =>
    obtain ⟨bounded,inj,fixed⟩ :=
      ih (fun i h => fit i (by omega)) (fun i hi j hj => unique i (by omega) j (by omega))
    let a := rename code k (code k)
    have less : a < m := bounded _ (fit k (by omega))
    have ne (i) (hi : i < k) : a ≠ i := by
      intro eq
      have same := inj _ _ (eq.trans (fixed _ hi).symm)
      have := unique k (by omega) i (by omega) same
      omega
    have room : k ≤ a := Nat.le_of_not_lt fun h => ne a h rfl
    refine ⟨?_,?_,?_⟩
    · intro x h
      have := bounded x h
      change exchange a k (rename code k x) < m
      unfold exchange
      grind
    · intro x y eq
      apply inj
      unfold rename at eq
      simp only [exchange] at eq
      grind
    · intro i h
      change exchange a k (rename code k (code i)) = i
      by_cases last : i = k
      · subst i
        simp [exchange,a]
      · have hi : i < k := by omega
        simp [exchange,fixed i hi,Ne.symm (ne i hi),last]

def names (g : Row k O X → Nat) (i : Nat) :=
  if h : i < k then g (.mark ⟨i,h⟩) else 0

def reuse (g : Row k O X → Nat) (x : X) := rename (names g) k (g (.fresh x))

/-- Reassign the compiler's symbols, preserving every old wire value. -/
theorem preserve {g} (ok : (joint p v).Fits m g) : Extends p v m (reuse g) := by
  obtain ⟨limit,locality,decode⟩ := ok
  have bounded (i) (hi : i < k) : names g i < m := by
    simpa [names,hi] using limit (.mark ⟨i,hi⟩)
  have unique (i) (hi : i < k) (j) (hj : j < k) (eq : names g i = names g j) : i = j := by
    simp [names,hi,hj] at eq
    have h := decode (.mark ⟨i,hi⟩) (.mark ⟨j,hj⟩) rfl eq
    simpa [joint] using h
  obtain ⟨fit,inj,fixed⟩ := aligned (names g) bounded unique
  have named (i : Fin k) : rename (names g) k (g (.mark i)) = i.val := by
    simpa [names] using fixed i.val i.isLt
  have same : install p (reuse g) = rename (names g) k ∘ g := by
    funext row
    cases row with
    | mark i => exact (named i).symm
    | old a =>
      have eq := locality (.old a) (.mark (p.code a)) rfl
      simp [install,eq,named]
    | fresh => rfl
  apply (install_iff p v _).mp
  rw [same]
  exact ⟨fun x => fit _ (limit x),fun x y h => congrArg (rename (names g) k) (locality x y h),
    fun x y h eq => decode x y h (inj _ _ eq)⟩

variable [DecidableEq O] [DecidableEq X] {rows : List (Row k O X)} (all : ∀ r, r ∈ rows)

include all in
theorem optimum {g} (yes : (joint p v).solve rows = some (m,g)) :
    Extends p v m (reuse g) ∧ ∀ b f, Extends p v b f → m ≤ b := by
  obtain ⟨fit,least⟩ := (joint p v).minimum all yes
  exact ⟨preserve _ _ fit,fun b f h => least b (install p f) ((install_iff _ _ _).mpr h)⟩

include all in
theorem impossible : (joint p v).solve rows = none ↔ ∀ b f, ¬ Extends p v b f := by
  constructor
  · intro no b f h
    obtain ⟨x,y,eq⟩ := ((joint p v).refusal all).mp no
    exact (joint p v).impossible eq _ (((install_iff p v _).mpr h).2)
  · intro no
    cases sol : (joint p v).solve rows with
    | none => rfl
    | some pair => exact False.elim (no _ _ (optimum p v all sol).1)

#print axioms install_iff
#print axioms preserve
#print axioms optimum
#print axioms impossible

section Switch

variable {n d : Nat} (small : d ≤ n) (change : Fin n → Fin n)

/-- Either receiver state remains possible for each of the first d
    symbol names. Other old messages cannot arrive. -/
def pending (h : d ≤ n) : Pending n (Fin d × Bool) where
  code o := ⟨o.1.val,Nat.lt_of_lt_of_le o.1.isLt h⟩
  known o := [o.2.toNat]
  target o := [o.1.val]

def next : Views (Fin n × Bool) where
  stored x := [x.1.val]
  known x := [x.2.toNat]
  target x := [if x.2 then (change x.1).val else x.1.val]

def shift (d : Nat) (x : Fin n × Bool) := d + x.1.val

theorem enough : Extends (pending small) (next change) (d+n) (shift d) := by
  refine ⟨by omega,⟨?_,?_,?_⟩,?_,?_⟩
  · exact fun x => Nat.add_lt_add_left x.1.isLt _
  · rintro ⟨i,b⟩ ⟨j,c⟩
    simp [next,shift]
  · rintro ⟨i,b⟩ ⟨j,c⟩
    cases b <;> cases c <;> simp [next,shift,← Fin.ext_iff] <;> grind
  · rintro ⟨i,b⟩ ⟨j,c⟩
    simp [pending]
  · rintro ⟨i,b⟩ ⟨j,c⟩ _ eq
    simp [pending,shift] at eq
    omega

/-- A new message must work in both receiver states. The old answer
    would have to equal two distinct new answers. -/
theorem reserved (diff : ∀ i, change i ≠ i) {f}
    (ok : Extends (pending small) (next change) m f) (i : Fin n) : d ≤ f (i,false) := by
  apply Nat.le_of_not_lt
  intro lt
  let a : Fin d := ⟨f (i,false),lt⟩
  have same := ok.2.1.2.1 (i,false) (i,true) rfl
  have l := ok.2.2.2 (a,false) (i,false) rfl rfl
  have r := ok.2.2.2 (a,true) (i,true) rfl same
  apply diff i
  exact Fin.ext (List.cons.inj (r.symm.trans l)).1

theorem necessary (diff : ∀ i, change i ≠ i) {f}
    (ok : Extends (pending small) (next change) m f) : d+n ≤ m := by
  let g := fun i => f (i,false) - d
  have ge := reserved small change diff ok
  have nd : ((List.finRange n).map g).Nodup := by
    rw [List.Nodup,List.pairwise_map]
    apply (List.nodup_finRange n).imp
    intro i j ne eq
    have := ge i
    have := ge j
    unfold g at eq
    have same : f (i,false) = f (j,false) := by omega
    have ans := ok.2.1.2.2 (i,false) (j,false) rfl same
    exact ne (Fin.ext (List.cons.inj ans).1)
  have sub : (List.finRange n).map g ⊆ List.range (m-d) := by
    intro x h
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    have := ge i
    have := ok.2.1.1 (i,false)
    apply List.mem_range.mpr
    unfold g
    omega
  have := nd.length_le_of_subset sub
  simp at this
  have := ok.1
  omega

#print axioms enough
#print axioms reserved
#print axioms necessary

end Switch

/-- Solve the two-move case. Reverse the installed names in the test
    order so that the solver has to account for the old numbering. -/
def scoreboard (d : Nat) (h : d ≤ 2) : Option Nat := do
  let turns := fun n => (List.finRange n).flatMap fun i => [(i,false),(i,true)]
  let past := pending h
  let future := next (n := 2) fun i => ⟨1 - i.val,by omega⟩
  let tests := ((List.finRange 2).reverse.map Row.mark ++
    (turns d).map Row.old ++ (turns 2).map Row.fresh)
  let (budget,g) ← (joint past future).solve tests
  let table := install past (reuse g)
  guard (tests.all fun x => table x < budget && tests.all fun y =>
    (joint past future).known x != (joint past future).known y ||
    table x != table y || (joint past future).target x == (joint past future).target y)
  return budget

#guard scoreboard 0 (by decide) == some 2
#guard scoreboard 1 (by decide) == some 3
#guard scoreboard 2 (by decide) == some 4

end Overlap
