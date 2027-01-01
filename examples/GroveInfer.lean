import GroveClosure

namespace Koto.Grove
open Braid
variable {I X Q R Y : Type}

def mask (g : Q → X → Y) (p : X → Bool) (q : Q) (x : X) :=
  if p x then some (g q x) else none

def blockCheck [DecidableEq R] [DecidableEq Y] (x : Cover X) (q : Cover Q)
    (r : Q → X → R) (g : Q → X → Y) (n : Nat) (p : X → Bool) :=
  (every x fun i => every x fun j => every q fun t =>
    decide (p i = true → p j = true → r t i = r t j)) &&
  within x ⟨[()],fun _ => by simp⟩ (fun _ => ()) n q (mask g p)

theorem blockSpec [DecidableEq R] [DecidableEq Y] {n : Nat} [NeZero n]
    (x : Cover X) (q : Cover Q) (r : Q → X → R) (g : Q → X → Y) (p : X → Bool) :
    blockCheck x q r g n p = true ↔ (demand r g (Fin n)).ok (fun i => p i = true) := by
  simp only [blockCheck,Bool.and_eq_true,everyIff,decide_eq_true_eq,withinIff]
  constructor
  · rintro ⟨w,e,h⟩
    refine ⟨fun i j a b => funext fun v => w i j v a b,e (),fun i a v t b => ?_⟩
    simpa [mask,a] using h i v t b
  rintro ⟨w,e,h⟩
  refine ⟨fun i j t a b => congrFun (w i j a b) t,fun _ => e,?_⟩
  intro i v t a
  by_cases b : p i = true
  · simp only [mask,b,h i b v t a]
  · simp [mask,b]

namespace System
variable {s : System I} [DecidableEq s.Atom] (m : s.Menu)

def testAll (l : List s.Atom) :=
  every m.atoms fun a => m.check a.1 (fun y => decide (mem l a.1 a.2.1 y))

theorem allIff (l : List s.Atom) : testAll m l = true ↔ s.Pass (mem l) := by
  simp only [testAll,everyIff,m.checked,decide_eq_true_eq]
  exact ⟨fun h i x => h ⟨i,x,x⟩,fun h a => h a.1 a.2.1⟩

def pairs := m.atoms.items.filter fun a => testAll m (force m a.1 a.2.1 a.2.2)

theorem candidates : mem (pairs m) = s.possible := by
  funext i x y
  apply propext
  simp only [mem,pairs,List.mem_filter,m.atoms.full,true_and,allIff,forced,possible]

def inferReports : Option (List s.Atom) :=
  let l := pairs m
  if (next m l).all (fun a => decide (a ∈ l)) && testAll m l then some l else none

def Correct (s : System I) : Option (List s.Atom) → Prop
  | some l => s.Greatest (mem l)
  | none => ¬∃ p, s.Greatest p

theorem synthesis : s.Correct (inferReports m) := by
  have eq : ((next m (pairs m)).all (fun a => decide (a ∈ pairs m)) &&
      testAll m (pairs m)) = true ↔ s.Legal s.possible := by
    rw [Bool.and_eq_true,allIff]
    have h : (next m (pairs m)).all (fun a => decide (a ∈ pairs m)) = true ↔
        next m (pairs m) ⊆ pairs m := by
      simp only [List.all_eq_true,decide_eq_true_eq]
      exact ⟨fun p _ => p _,fun p _ a => p a⟩
    rw [h,exactStep,candidates]
    rfl
  unfold inferReports
  dsimp
  split
  · next ok =>
    rw [Correct,candidates]
    exact ⟨eq.mp ok,fun _ h => s.maximal h⟩
  · next no =>
    exact fun h => no (eq.mpr (s.principal.mp h))

/-- A canonical message is a finite row of membership bits. -/
def message (l : List s.Atom) (i : I) (x : s.Val i) :=
  (m.vals i).items.map (fun y => decide (mem l i x y))

theorem realizes {l : List s.Atom} (h : inferReports m = some l)
    (i : I) (x y : s.Val i) :
    message m l i x = message m l i y ↔ s.possible i x y := by
  have w := synthesis m
  rw [h,Correct] at w
  have eq : mem l = s.possible := by
    funext j a b
    apply propext
    refine ⟨s.maximal w.1 j a b,fun v => ?_⟩
    obtain ⟨p,u,v⟩ := (s.exactPair j a b).mp v
    exact w.2 p u j a b v
  rw [message,message,List.map_inj_left]
  constructor
  · intro k
    have z := k y ((m.vals i).full _)
    have yy := (w.1.1.eqv i).refl y
    rw [← eq]
    exact of_decide_eq_true (z.trans (decide_eq_true yy))
  intro b j _
  rw [← eq] at b
  have c := w.1.1.eqv i
  exact Bool.eq_iff_iff.mpr (by
    simp only [decide_eq_true_eq]
    exact ⟨c.trans (c.symm b),c.trans b⟩)

end System
end Koto.Grove
