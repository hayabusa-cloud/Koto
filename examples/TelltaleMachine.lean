import TelltaleTables
import TelltaleBranching

namespace Koto.Telltale
open Braid
variable {S : Type} {n m : Nat}

abbrev Code (S : Type) (n m : Nat) := S → Image S n m
abbrev Data (S : Type) (n : Nat) := S → Fin n

structure Trace (S : Type) (n : Nat) where
  memory : Data S n
  events : List (Data S n × Data S n)
  reads : Nat

def charge (sites : List S) (bill : S → Nat) := (sites.map bill).sum

theorem uniform (sites : List S) (bill : S → Nat) (h : ∀ i, bill i = 2) :
    charge sites bill = 2 * sites.length := by
  induction sites with
  | nil => simp [charge]
  | cons i t ih =>
    simp only [charge,List.map_cons,List.sum_cons,h,List.length_cons] at *
    omega

variable [NeZero n] [NeZero m]

def machine (sites : List S) :
    List (Code S n m) → Data S n → List (Data S m) → Option (Trace S n)
  | [],q,[] => some ⟨q,[],0⟩
  | c::cs,q,b::bs => do
    let tx := fun i => publish (c i) (q (c i).src)
    let rx := fun i => settle (c i) (q i) (tx i).1 (b i)
    let t ← machine sites cs (fun i => (rx i).1.1) bs
    return ⟨t.memory, (fun i => (tx i).1,fun i => (rx i).1.2)::t.events,
      charge sites (fun i => (tx i).2 + (rx i).2) + t.reads⟩
  | _,_,_ => none

def compile : Board S n → List (Frame S n m) → List (Code S n m)
  | _,[] => []
  | q,f::fs => build q f :: compile (update q f) fs

def inputs (fs : List (Frame S n m)) (x : Fin n) :=
  fs.map fun f => fun i => (f i).observe x

def ideal (x : Fin n) (size : Nat) :
    Board S n → List (Frame S n m) → Trace S n
  | q,[] => ⟨fun i => q i x,[],0⟩
  | q,f::fs =>
    let t := ideal x size (update q f) fs
    ⟨t.memory,(fun i => emit q (f i) x,fun i => (f i).reply x)::t.events,
      2 * size + t.reads⟩

theorem install (sites : List S) (x : Fin n) (q : Board S n) (fs : List (Frame S n m))
    (h : serves q fs) :
    machine sites (compile q fs) (fun i => q i x) (inputs fs x) =
      some (ideal x sites.length q fs) := by
  induction fs generalizing q with
  | nil => rfl
  | cons f fs ih =>
    obtain ⟨_,p⟩ := h
    have a := (best p (refl _)).1
    rw [List.map_cons,valid,← executes] at a
    have t := ih (update q f) ⟨_,implements a.2⟩
    have out (i : S) : publish (build q f i) (q (build q f i).src x) =
        (emit q (f i) x,1) := sent _ _ _ _
    simp only [inputs] at t
    simp only [compile,inputs,List.map_cons,machine,out,received q f _ x a.1,t,ideal]
    rw [uniform sites _ (fun _ => rfl)]
    rfl

omit [NeZero m] in
theorem cost (x : Fin n) (size : Nat) (q : Board S n) (fs : List (Frame S n m)) :
    (ideal x size q fs).reads = 2 * size * fs.length := by
  induction fs generalizing q with
  | nil => simp [ideal]
  | cons f fs ih =>
    simp only [ideal,ih,List.length_cons,Nat.mul_succ]
    exact Nat.add_comm _ _

theorem disclosure (q : Board S n) (f : Frame S n m) (i : S) (x y : Fin n)
    (e : (f i).permit x = (f i).permit y) :
    publish (build q f i) (q (f i).sender x) =
      publish (build q f i) (q (f i).sender y) := by
  rw [sent,sent]
  exact congrArg (fun z => (z,1)) ((signal_eq _ _ _ _).mpr (.hidden e))

theorem retire (q : Board S n) (f : Frame S n m) (i : S) (d : (f i).retain = false)
    (old spare msg : Fin n) (reading : Fin m) :
    settle (build q f i) old msg reading = settle (build q f i) spare msg reading := by
  unfold settle build
  simp only [one,memory,d,Bool.false_eq_true,↓reduceIte]

end Koto.Telltale
