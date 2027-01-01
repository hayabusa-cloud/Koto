import PilotContext

/-! Quotient a machine once for the entire horizon. At every public
branch the surviving row numbers are pairwise distinguishable. -/
namespace Koto.Pilot
open Mosaic
variable {S H : Type} {n k : Nat}

def reached (f : Move S n) (P : S → Prop) (r : S) := ∃ q, P q ∧ ∃ a, (f q a).2 = r

def Reduced : Block S n → (S → Prop) → Prop
  | [],_ => True
  | f::b,P =>
      (∀ q, P q → ∀ r, P r → Agree (f::b) q r → q = r) ∧ Reduced b (reached f P)

def machine (n : Nat) (code : List Table) : Block Nat n :=
  code.map fun tab => fetch tab

variable {b : Block S n} {f : Move S n} {P R : S → Prop}

theorem Reduced.subset (h : Reduced b R) (sub : ∀ q, P q → R q) : Reduced b P := by
  induction b generalizing P R with
  | nil => trivial
  | cons f b ih =>
    rw [Reduced] at h ⊢
    refine ⟨fun q a r d => h.1 q (sub q a) r (sub r d),ih h.2 ?_⟩
    rintro x ⟨q,m,i,e⟩
    exact ⟨q,sub _ m,i,e⟩

theorem machinePlay (code : List Table) (q : Nat) (w : List (Fin n)) :
    play (machine n code) q w = execute code q w := by
  induction code generalizing q w with
  | nil => rfl
  | cons t ts ih =>
    cases w with
    | nil => rfl
    | cons a w => exact congrArg (List.cons (fetch t q a).1) (ih _ _)

variable [BEq S] [LawfulBEq S] {d : List S}

def installed (b : Block S n) (d : List S) [BEq S] : Block Nat n :=
  machine n (build b d).code

def labels (b : Block S n) (d : List S) [BEq S] (i : Nat) :=
  ∃ q, q ∈ d ∧ (build b d).label q = i

theorem compiled (b : Block S n) (d : List S) (q : S) (m : q ∈ d) :
    Same (installed b d) ((build b d).label q) b q :=
  fun w => (machinePlay _ _ _).trans (correct m w)

omit [LawfulBEq S] in
theorem sizeLaw (b : Block S n) (d : List S) : (installed b d).length = b.length := by
  induction b generalizing d with
  | nil => rfl
  | cons f b ih => exact congrArg Nat.succ (ih (next f d))

theorem reduced (b : Block S n) (d : List S) : Reduced (installed b d) (labels b d) := by
  induction b generalizing d with
  | nil => trivial
  | cons f b ih =>
    let tail := build b (next f d)
    let tab := rows d f tail.label
    change Reduced (fetch tab :: installed b (next f d)) (labels (f::b) d)
    rw [Reduced]
    constructor
    · rintro i ⟨q,m,rfl⟩ j ⟨r,l,rfl⟩ a
      apply (label_iff m l).mpr
      intro w
      exact ((compiled (f::b) d q m w).symm.trans (a w)).trans (compiled (f::b) d r l w)
    apply (ih (next f d)).subset
    rintro y ⟨i,⟨q,m,rfl⟩,a,rfl⟩
    exact ⟨_,advance (a:=a) m,(congrArg Prod.snd (lookup (f:=f) (a:=a) m tail.label)).symm⟩

theorem transparent (b : Block S n) (d : List S) (home : Fin k) (G : Goal k) :
    Can (installed b d) (labels b d) home G ↔ Can b (fun q => q ∈ d) home G := by
  constructor
  · intro h
    apply h.pull (sizeLaw b d).symm
    intro q m
    exact ⟨_,⟨q,m,rfl⟩,fun w => (compiled b d q m w).symm⟩
  intro h
  apply h.pull (sizeLaw b d)
  rintro q ⟨x,m,rfl⟩
  exact ⟨x,m,compiled b d x m⟩

omit [LawfulBEq S] in
theorem initial (b : Block S n) (q : S) : labels b [q] = (fun i => i ∈ [0]) := by
  funext i
  apply propext
  simp [labels,root,eq_comm]

end Koto.Pilot
