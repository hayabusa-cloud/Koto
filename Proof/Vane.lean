import Proof.Parallax

/-! Withdrawal with delayed copies and changing routes. Locations can
include an in-flight message or a generation-specific receive gate. -/
namespace Koto.Vane

abbrev Set (X : Type) := X → Prop
abbrev Edge (X : Type) := X → X → Prop

variable {X A Q : Type} {s t v : Set X} {x y : X}

def Sub (s t : Set X) := ∀ x, s x → t x
def meet (s t : Set X) := ∃ x, s x ∧ t x
def cut (s kill : Set X) : Set X := fun x => s x ∧ ¬kill x

variable (route : A → Edge X)

/-- The maximal successor permits fan-out. Retention at a location,
like forwarding, requires an explicit edge. No minting after freeze. -/
def image (s : Set X) (a : A) : Set X := fun y => ∃ x, s x ∧ route a x y
def run (s : Set X) (w : List A) := w.foldl (image route) s

/-- The real system may retain any subset, including all or none. -/
inductive Real : Set X → List A → Set X → Prop
  | nil (s : Set X) : Real s [] s
  | move {s t v : Set X} {a w} : Sub t (image route s a) → Real t w v → Real s (a::w) v

variable {route} {w : List A} {a : A}

theorem monotone (h : Sub s t) : Sub (image route s a) (image route t a) :=
  fun _ ⟨i,m,e⟩ => ⟨i,h i m,e⟩

theorem exactRun (route : A → Edge X) (s : Set X) (w : List A) :
    Real route s w (run route s w) := by
  induction w generalizing s with
  | nil => exact .nil _
  | cons _ _ ih => exact .move (fun _ => id) (ih _)

theorem bounds (r : Real route s w t) (le : Sub s v) : Sub t (run route v w) := by
  induction r generalizing v with
  | nil => exact le
  | move sub _ ih => exact ih (v := image route v _) fun x h => monotone le x (sub x h)

def pull (route : A → Edge X) : List A → Set X → Set X
  | [], d => d
  | a::w, d => fun i => ∃ j, route a i j ∧ pull route w d j

theorem transpose (route : A → Edge X) (s : Set X) (w : List A) (d : Set X) :
    meet (run route s w) d ↔ meet s (pull route w d) := by
  induction w generalizing s with
  | nil => exact Iff.rfl
  | cons a w ih =>
    rw [show run route s (a::w) = run route (image route s a) w from rfl,ih]
    exact ⟨fun ⟨j,⟨i,source,hop⟩,tail⟩ => ⟨i,source,j,hop,tail⟩,
      fun ⟨i,source,j,hop,tail⟩ => ⟨j,⟨i,source,hop⟩,tail⟩⟩

theorem compose (route : A → Edge X) (w z : List A) (d : Set X) :
    pull route (w ++ z) d = pull route w (pull route z d) := by
  induction w with
  | nil => rfl
  | cons _ _ ih => simp only [List.cons_append,pull,ih]

/-- Each observation specifies its own route word and dangerous sinks.
Include every observable prefix if intermediate exposure matters. -/
structure Probe (A X : Type) where
  history : List A
  sink : Set X

def risk (route : A → Edge X) (s : Set X) (p : Probe A X) :=
  ∃ t, Real route s p.history t ∧ meet t p.sink

def danger (route : A → Edge X) (tests : Probe A X → Prop) : Set X :=
  fun i => ∃ p, tests p ∧ pull route p.history p.sink i

theorem exactRisk (route : A → Edge X) (s : Set X) (p : Probe A X) :
    risk route s p ↔ meet s (pull route p.history p.sink) := by
  rw [← transpose]
  exact ⟨fun ⟨_,path,i,k,m⟩ => ⟨i,bounds path (fun _ => id) i k,m⟩,
    fun h => ⟨_,exactRun _ _ _,h⟩⟩

def Clear (route : A → Edge X) (tests : Probe A X → Prop) (s : Set X) :=
  ∀ p, tests p → ¬risk route s p

variable {tests : Probe A X → Prop}

theorem release : Clear route tests s ↔ ¬meet s (danger route tests) := by
  constructor
  · rintro h ⟨i,k,p,ok,tail⟩
    exact h p ok ((exactRisk _ _ _).mpr ⟨i,k,tail⟩)
  intro no p ok hazard
  obtain ⟨i,k,tail⟩ := (exactRisk _ _ _).mp hazard
  exact no ⟨i,k,p,ok,tail⟩

/-- Unique least withdrawal at a frozen cut when any initial location
can be neutralized. An unscreened dangerous copy has a real execution. -/
theorem least {kill : Set X} :
    Clear route tests (cut s kill) ↔ ∀ i, s i → danger route tests i → kill i := by
  rw [release]
  exact ⟨fun no i initial bad => Classical.byContradiction (fun h => no ⟨i,⟨initial,h⟩,bad⟩),
    fun all ⟨i,⟨initial,kept⟩,bad⟩ => kept (all _ initial bad)⟩

/-- Observers sharing a movement law can be linked by union of the
admissible future tests. Their least withdrawal sets combine exactly. -/
theorem link {other : Probe A X → Prop} :
    Clear route (fun p => tests p ∨ other p) s ↔ Clear route tests s ∧ Clear route other s :=
  ⟨fun h => ⟨fun p a => h p (.inl a),fun p b => h p (.inr b)⟩,
    fun ⟨h,g⟩ p m => m.elim (h p) (g p)⟩

/-- The images of singleton roots in the entire space of tests. -/
def signature (route : A → Edge X) (tests : Probe A X → Prop) (i : X) (p : Probe A X) :=
  tests p ∧ pull route p.history p.sink i

def Equivalent (route : A → Edge X) (tests : Probe A X → Prop) (s t : Set X) :=
  ∀ p, tests p → (risk route s p ↔ risk route t p)

def Private (route : A → Edge X) (tests : Probe A X → Prop) (i : X) :=
  ∃ p, signature route tests i p ∧ ∀ j, signature route tests j p → j = i

/-- Every snapshot must survive losslessly exactly if each possible
copy has a continuation that can expose it alone. The converse uses
the full snapshot and its one-coordinate puncture. -/
theorem faithful (route : A → Edge X) (tests : Probe A X → Prop) :
    (∀ s t, Equivalent route tests s t → s = t) ↔ ∀ i, Private route tests i := by
  constructor
  · intro all i
    apply Classical.byContradiction
    intro miss
    have eq : Equivalent route tests (fun _ => True) (fun j => j ≠ i) := by
      intro p ok
      rw [exactRisk,exactRisk]
      constructor
      · rintro ⟨j,_,h⟩
        by_cases e : j = i
        · subst j
          apply Classical.byContradiction
          intro no
          exact miss ⟨p,⟨ok,h⟩,fun k q => Classical.byContradiction
            (fun ne => no ⟨k,ne,q.2⟩)⟩
        exact ⟨_,e,h⟩
      exact fun ⟨j,_,h⟩ => ⟨j,trivial,h⟩
    have yes : (fun j => j ≠ i) i := (congrFun (all _ _ eq) i).mp trivial
    exact yes rfl
  intro priv s t eq
  funext i
  obtain ⟨p,⟨ok,h⟩,only⟩ := priv i
  have iff (m : Set X) : risk route m p ↔ m i := by
    rw [exactRisk]
    exact ⟨fun ⟨j,a,b⟩ => (only j ⟨ok,b⟩) ▸ a,fun a => ⟨_,a,h⟩⟩
  exact propext ((iff s).symm.trans ((eq p ok).trans (iff t)))

def next (tests : Probe A X → Prop) (a : A) : Probe A X → Prop :=
  fun q => tests ⟨a::q.history,q.sink⟩

theorem derivative (h : Equivalent route tests s t) (a : A) :
    Equivalent route (next tests a) (image route s a) (image route t a) := by
  intro p ok
  have old := h ⟨a::p.history,p.sink⟩ ok
  simp only [exactRisk,← transpose] at old ⊢
  exact old

theorem advance (h : Clear route tests s) (step : Sub t (image route s a)) :
    Clear route (next tests a) t :=
  fun p ok ⟨_,r,bad⟩ => h ⟨a::p.history,p.sink⟩ ok ⟨_,.move step r,bad⟩

/-- If the environment offers a new route at each step, this guard
admits the greatest prefix-closed language avoiding a fixed sink. -/
def allow (route : A → Edge X) (d : Set X) : Set X → List A → Prop
  | s, [] => ¬meet s d
  | s, a::w => ¬meet s d ∧ allow route d (image route s a) w

theorem maximal (route : A → Edge X) (d s : Set X) (w : List A) :
    allow route d s w ↔ ∀ u v, w = u ++ v → ¬risk route s ⟨u,d⟩ := by
  simp only [exactRisk,← transpose]
  induction w generalizing s with
  | nil =>
    constructor
    · intro h u v e
      obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.mp e.symm
      exact h
    exact fun h => h [] [] rfl
  | cons a w ih =>
    rw [allow,ih]
    constructor
    · rintro ⟨now,later⟩ (_|⟨b,tail⟩) rest eq
      · exact now
      obtain ⟨rfl,h⟩ := List.cons.inj eq
      exact later tail rest h
    exact fun h => ⟨h [] _ rfl,fun u v e => h (a::u) v (congrArg (List.cons a) e)⟩

namespace Word
open Parallax.Word
variable {n : Nat}

abbrev Matrix (A : Type) (n : Nat) := A → Fin n → Fin n → Bool
def rel (m : Matrix A n) : A → Edge (Fin n) := fun a i j => m a i j
def bits (x : BitVec n) : Set (Fin n) := fun i => x[i.val]
def pack (f : Fin n → Bool) := mask ((List.finRange n).filter f)

theorem packed (f : Fin n → Bool) (i : Fin n) : bits (pack f) i ↔ f i := by
  simp [bits,pack,member]

def back (m : Matrix A n) : List A → BitVec n → BitVec n
  | [], d => d
  | a::w,d =>
    let t := back m w d
    pack fun i => (List.finRange n).any fun j => m a i j && t[j.val]

theorem backward (m : Matrix A n) (w : List A) (d : BitVec n) :
    bits (back m w d) = pull (rel m) w (bits d) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    funext i
    rw [back, pull, ← ih]
    apply propext
    rw [packed]
    simp [List.any_eq_true,rel,bits]

abbrev Program (A : Type) (n : Nat) := List (List A × BitVec n)

def compile (m : Matrix A n) : Program A n → BitVec n
  | [] => 0
  | (w,d)::ps => back m w d ||| compile m ps

def testsOf (ps : Program A n) (p : Probe A (Fin n)) :=
  ∃ k ∈ ps, p = ⟨k.1,bits k.2⟩

theorem masks (m : Matrix A n) (ps : Program A n) :
    bits (compile m ps) = danger (rel m) (testsOf ps) := by
  funext i
  induction ps with
  | nil => simp [compile,bits,danger,testsOf]
  | cons k ps ih =>
    rcases k with ⟨w,d⟩
    have l (x y : BitVec n) : bits (x ||| y) i = (bits x i ∨ bits y i) := by simp [bits]
    rw [compile,l,backward,ih]
    apply propext
    constructor
    · rintro (h|⟨p,⟨k,mem,e⟩,bad⟩)
      · exact ⟨_,⟨_,.head _,rfl⟩,h⟩
      exact ⟨p,⟨_,.tail _ mem,e⟩,bad⟩
    rintro ⟨p,⟨k,mem,rfl⟩,bad⟩
    rcases List.mem_cons.mp mem with rfl|mem
    · exact .inl bad
    exact .inr ⟨_,⟨k,mem,rfl⟩,bad⟩

/-- The retained code is one immediate mask. The result word both
lists the required acknowledgments and serves as a zero-test. -/
theorem residual (m : Matrix A n) (ps : Program A n) (x kill : BitVec n) :
    Clear (rel m) (testsOf ps) (cut (bits x) (bits kill)) ↔
      (x &&& compile m ps) &&& kill = x &&& compile m ps := by
  rw [least,← masks]
  constructor
  · intro all
    apply BitVec.eq_of_getElem_eq
    intro i hi
    have h := all ⟨i,hi⟩
    simp only [bits] at h
    simp only [BitVec.getElem_and]
    cases a : x[i] <;> cases b : (compile m ps)[i] <;> simp_all
  intro eq i a b
  have h := congrArg (fun t : BitVec n => t[i.val]) eq
  simp only [bits] at *
  simpa [a,b] using h

/-- A direct interpreter issues one intersection per route and
merges the answers. The second field counts binary word operations. -/
def direct (m : Matrix A n) (x : BitVec n) : Program A n → BitVec n × Nat
  | [] => (0,0)
  | (w,d)::ps =>
    let r := direct m x ps
    ((x &&& back m w d) ||| r.1,r.2 + 2)

def lower (m : Matrix A n) (ps : Program A n) : Option (BitVec n) :=
  if ps.isEmpty then none else some (compile m ps)

def exec (x : BitVec n) : Option (BitVec n) → BitVec n × Nat
  | none => (0,0)
  | some k => (x &&& k,1)

theorem fusion (m : Matrix A n) (ps : Program A n) (x : BitVec n) :
    (exec x (lower m ps)).1 = (direct m x ps).1 ∧
    (exec x (lower m ps)).2 = min 1 ps.length ∧ (direct m x ps).2 = 2 * ps.length := by
  have eq : direct m x ps = (x &&& compile m ps,2 * ps.length) := by
    induction ps with
    | nil => simp [direct,compile]
    | cons k ps ih =>
      rcases k with ⟨w,d⟩
      simp only [direct,ih,compile,List.length_cons,Prod.mk.injEq]
      refine ⟨?_,by omega⟩
      apply BitVec.eq_of_getElem_eq
      intro i hi
      simp only [BitVec.getElem_and,BitVec.getElem_or]
      cases x[i] <;> simp
  rw [eq]
  cases ps with
  | nil => simp [lower,exec,compile]
  | cons => simp [lower,exec]

end Word
end Koto.Vane
