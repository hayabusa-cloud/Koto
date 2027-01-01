import CutProduct

/-! A script names only the address of each next operation. A new
phase at that address must be installed by the operation itself.
The survivor must identify every prefix. -/
namespace Koto.CutSchedule
open CutEvidence
variable {A : Type} {n : Nat}

def script (atCell : Fin n → A) : World (Fin (n+1)) A Unit Unit (Fin (n+1)) where
  edge x y := ∃ i : Fin n, x = i.castSucc ∧ y = i.succ
  writes x _ a := ∃ i : Fin n, x = i.castSucc ∧ a = atCell i
  live _ _ := True
  sees _ _ := ()
  reads _ _ := True
  need i := i

variable (atCell : Fin n → A) {L : A → Type}

def Local (f : Mark (Fin (n+1)) L) :=
  ∀ i a, a ≠ atCell i → f i.succ a = f i.castSucc a

def Unique (f : Mark (Fin (n+1)) L) := ∀ i j, f i = f j → i = j

theorem place (f : Mark (Fin (n+1)) L) :
    Works (script atCell) f ↔ Local atCell f ∧ Unique f := by
  constructor
  · rintro ⟨frame,sep⟩
    constructor
    · intro i a ne
      refine (frame _ _ ⟨i,rfl,rfl⟩ a ?_).symm
      rintro ⟨j,eq,h⟩
      have ij : i = j := Fin.castSucc_inj.mp eq
      exact ne (ij.symm ▸ h)
    intro i j eq
    apply Classical.byContradiction
    intro ne
    obtain ⟨a,_,bad⟩ := sep () i j ⟨trivial,trivial,rfl,ne⟩
    exact bad (congrFun eq a)
  rintro ⟨frame,sep⟩
  constructor
  · rintro _ _ ⟨i,rfl,rfl⟩ a no
    exact (frame i a (fun h => no ⟨i,rfl,h⟩)).symm
  rintro _ x y ⟨_,_,_,ne⟩
  apply Classical.byContradiction
  intro no
  exact ne (sep x y (funext fun a => Classical.byContradiction fun h => no ⟨a,trivial,h⟩))

/-- The changed field must carry a new value even when an ordinary
effect coincidentally writes its input back. -/
theorem fresh {f : Mark (Fin (n+1)) L} (ok : Local atCell f) (unique : Unique f) (i : Fin n) :
    f i.succ (atCell i) ≠ f i.castSucc (atCell i) := by
  intro eq
  have e : i.succ = i.castSucc := unique _ _ (by
    funext a
    by_cases v : a = atCell i
    · exact v ▸ eq
    exact ok i a v)
  have := congrArg Fin.val e
  simp at this

open CutLocal CutProduct

def scan (A : Type) (n : Nat) : Port (Fin (n+1)) A Unit :=
  ⟨fun _ _ _ => (),fun _ _ => True⟩

theorem online : Installed (script atCell) (scan A n) L ↔ Feasible (script atCell) L := by
  rw [test,existence]
  constructor
  · rintro ⟨f,h,_⟩
    exact ⟨f,h⟩
  rintro ⟨f,h⟩
  refine ⟨f,h,?_⟩
  rintro a x y z t ⟨⟨⟨i,rfl,rfl⟩,_⟩,⟨⟨j,rfl,rfl⟩,_⟩,_⟩ eq
  have e : i = j := Fin.castSucc_inj.mp
    (((place _ _).mp h).2 _ _ (funext fun b => eq b trivial))
  exact e ▸ rfl

theorem pathConnected : Connected (script atCell) := by
  intro f fw bw x y start
  have z : f 0 := by
    induction x using Fin.induction with
    | zero => exact start
    | succ i ih => exact ih (bw _ _ ⟨i,rfl,rfl⟩ start)
  induction y using Fin.induction with
  | zero => exact z
  | succ i ih => exact fw _ _ ⟨i,rfl,rfl⟩ ih

theorem changes : Moves (script atCell) := by
  rintro a x y ⟨⟨i,rfl,rfl⟩,_⟩ e
  have := congrArg Fin.val e
  simp at this

theorem separate {B : Type} {m : Nat} (other : Fin m → B) {M : B → Type} :
    Installed (interleave (script atCell) (script other))
      (isolate (scan A n) (scan B m)) (Both L M) ↔
    Feasible (script atCell) L ∧ Feasible (script other) M := by
  rw [compositional _ _ _ _ (pathConnected _) (pathConnected _) (changes _) (changes _)
    ⟨(),0,trivial⟩ ⟨(),0,trivial⟩,online,online]

variable [DecidableEq A]

def parity : Fin (n+1) → A → Bool := Fin.induction (fun _ => false)
  (fun i f a => if a = atCell i then !f a else f a)

theorem step (i : Fin n) (a : A) :
    parity atCell i.succ a = if a = atCell i then !(parity atCell i.castSucc a)
      else parity atCell i.castSucc a := by
  unfold parity
  rw [Fin.induction_succ]

theorem forced {f : Fin (n+1) → A → Bool} (ok : Local atCell f) (unique : Unique f)
    (i : Fin (n+1)) (a : A) :
    f i a = (f 0 a ^^ parity atCell i a) := by
  induction i using Fin.induction with
  | zero => simp [parity,Fin.induction_zero]
  | succ i ih =>
    rw [step]
    by_cases v : a = atCell i
    · subst a
      have ne := fresh atCell ok unique i
      rw [ih] at ne
      simp only [ite_true]
      revert ne
      cases f i.succ (atCell i) <;> cases f 0 (atCell i) <;>
        cases parity atCell i.castSucc (atCell i) <;> decide
    rw [ite_eq_right v,ok _ _ v,ih]

/-- One bit per cell suffices iff all prefix parity vectors differ.
No unobserved private strategy can improve on toggling. -/
theorem binary :
    Feasible (script atCell) (fun _ => Bool) ↔ Unique (parity atCell) := by
  rw [existence]
  constructor
  · rintro ⟨f,ok⟩ i j eq
    obtain ⟨l,u⟩ := (place _ _).mp ok
    exact u i j (funext fun a => by rw [forced atCell l u i,forced atCell l u j,eq])
  intro u
  exact ⟨parity atCell,(place _ _).mpr ⟨fun i a v => by rw [step,ite_eq_right v],u⟩⟩

end Koto.CutSchedule
