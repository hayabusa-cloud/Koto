import TelltaleLabel
import TelltaleSchedule
import FacetPlan

namespace Koto.Telltale
open Braid

variable {S : Type} {n m : Nat}

abbrev Board (S : Type) (n : Nat) := S → Row n

structure Inlet (S : Type) (n m : Nat) where
  sender : S
  permit : Row n
  retain : Bool
  observe : Fin n → Fin m
  reply : Row n

abbrev Frame (S : Type) (n m : Nat) := S → Inlet S n m

def know (q : Board S n) : State S (Fin n) := fun i => kernel (q i)

def edge (f : Frame S n m) (i : S) : Link S (Fin n) :=
  ⟨(f i).sender,i,kernel (f i).permit⟩

def slot (f : Frame S n m) : Slot S (Fin n) :=
  ⟨⟨fun e => ∃ i, e = edge f i,fun i => (f i).retain,
    fun i => kernel (f i).observe⟩,fun i => kernel (f i).reply⟩

def emit (q : Board S n) (a : Inlet S n m) := signal (q a.sender) a.permit

def memory [NeZero n] (a : Inlet S n m) (old : Fin n) :=
  if a.retain then old else 0

variable [NeZero n]

def update (q : Board S n) (f : Frame S n m) : Board S n := fun i =>
  let line := emit q (f i)
  classify fun x => (memory (f i) (q i x), line x, (f i).observe x)

theorem update_eq (q : Board S n) (f : Frame S n m) (i : S) (x y : Fin n) :
    update q f i x = update q f i y ↔
    memory (f i) (q i x) = memory (f i) (q i y) ∧
    emit q (f i) x = emit q (f i) y ∧ (f i).observe x = (f i).observe y := by
  simp only [update,classify_eq,Prod.mk.injEq]

theorem executes (q : Board S n) (f : Frame S n m) :
    know (update q f) = advance (slot f).phase (know q) := by
  have keep (i : S) (x y : Fin n) :
      memory (f i) (q i x) = memory (f i) (q i y) ↔
        ((f i).retain = true → q i x = q i y) := by
    cases e : (f i).retain <;> simp [memory,e]
  apply antisymm
  · intro i x y h
    obtain ⟨a,b,c⟩ := (update_eq _ _ _ _ _).mp h
    refine ⟨c,(keep _ _ _).mp a,?_⟩
    rintro _ ⟨j,rfl⟩ e
    change j = i at e
    subst j
    exact (signal_eq _ _ _ _).mp b
  rintro i x y ⟨c,a,b⟩
  exact (update_eq _ _ _ _ _).mpr ⟨(keep _ _ _).mpr a,
    (signal_eq _ _ _ _).mpr (b _ ⟨i,rfl⟩ rfl),c⟩

def answers (sites : Cover S) (q : Board S n) (f : Frame S n m) :=
  sites.items.all fun i => (List.finRange n).all fun x => (List.finRange n).all fun y =>
    q i x != q i y || (f i).reply x == (f i).reply y

omit [NeZero n] in
theorem answers_iff (sites : Cover S) (q : Board S n) (f : Frame S n m) :
    answers sites q f ↔ refines (know q) (slot f).due := by
  simp [answers,List.all_eq_true,sites.full,refines,know,slot,kernel]
  constructor
  · exact fun k i x y e => (k i x y).resolve_left (not_not_intro e)
  intro k i x y
  by_cases e : q i x = q i y
  · exact .inr (k i x y e)
  exact .inl e

def accepts (sites : Cover S) : Board S n → List (Frame S n m) → Bool
  | _, [] => true
  | q, f::fs =>
    let r := update q f
    answers sites r f && accepts sites r fs

theorem decides (sites : Cover S) (q : Board S n) (fs : List (Frame S n m)) :
    accepts sites q fs ↔ valid (know q) (fs.map slot) := by
  induction fs generalizing q with
  | nil => simp [accepts,valid]
  | cons f fs ih => simp only [accepts,Bool.and_eq_true,answers_iff,ih,executes,List.map_cons,valid]

def serves (q : Board S n) (fs : List (Frame S n m)) :=
  ∃ P, Play (know q) (fs.map slot) P

theorem exactPlan (sites : Cover S) (q : Board S n) (fs : List (Frame S n m)) :
    accepts sites q fs ↔ serves q fs := by
  rw [decides]
  exact ⟨fun e => ⟨_,implements e⟩,fun ⟨_,h⟩ => (best h (refl _)).1⟩

theorem deploy {X : Type} (offers : Cover X) (price : X → Nat) (sites : Cover S)
    (q : X → Board S n) (fs : X → List (Frame S n m)) :
    Facet.Optimal (fun x => serves (q x) (fs x)) price
      (Facet.pick offers (fun x => accepts sites (q x) (fs x)) price) :=
  Facet.optimal offers price fun _ => exactPlan _ _ _

end Koto.Telltale
