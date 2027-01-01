import KeelCut

/-! A direct implementation of the lower bound. Publish interior
increments and a final checkpoint. Use the terminal word first. -/
namespace Koto.KeelRead
open KeelCode KeelCut

structure Steps (X : Type) where
  delta : Board X
  advance : Board X
  retreat : Board X
  go : ∀ k a b, advance k a (delta k a b) = b
  back : ∀ k a b, retreat k b (delta k a b) = a

variable {X : Type} (p : Steps X) {n i j k : Nat} {s : World X} {g : Goal}

theorem difference : Difference p.delta where
  after k a := by
    intro x y e
    exact (p.go k a x).symm.trans ((congrArg (p.advance k a) e).trans (p.go k a y))
  before k b := by
    intro x y e
    exact (p.back k x b).symm.trans ((congrArg (p.retreat k b) e).trans (p.back k y b))

def publish (n : Nat) : Board X := fun k a b => if k = n then b else p.delta k a b

theorem lawful (n : Nat) : Law n (publish p n) where
  next k _ _ a := by
    intro x y e
    by_cases m : k = n
    · simpa [publish,m] using e
    exact (difference p).after k a (by simpa [publish,m] using e)
  prev k _ lt b := by
    intro x y e
    apply (difference p).before k b
    simpa [publish,Nat.ne_of_lt lt] using e

def start (get : Nat → X) : Nat → X → X
  | 0, a => a
  | k+1, a => start get k (p.retreat (k+1) a (get (k+1)))

def finish (get : Nat → X) (i : Nat) (a : X) : Nat → X
  | 0 => a
  | k+1 => p.advance (i+k+1) (finish get i a k) (get (i+k+1))

def total (n i : Nat) (a : X) (get : Nat → X) := if i = n then a else get n

def decode (n i : Nat) (b a : X) (get : Nat → X) (j : Nat) : X :=
  if j = i then if i = 0 then a else p.delta i b a
  else if j = 0 then start p get (i-1) b
  else if j = n then p.delta n (finish p get i a (n-1-i)) (get n)
  else get j

theorem retreatTo {get : Nat → X}
    (read : ∀ l, 0 < l → l ≤ k → get l = word p.delta s l) :
    start p get k (s k) = s 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [start,read _ (by omega) (by omega),word,p.back]
    exact ih fun l a b => read _ a (by omega)

theorem advanceTo {get : Nat → X}
    (read : ∀ l, i < l → l ≤ i+k → get l = word p.delta s l) :
    finish p get i (s i) k = s (i+k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have q := ih fun l a b => read l a (by omega)
    rw [finish,q,read _ (by omega) (by omega),word,Nat.add_sub_cancel,p.go,Nat.add_assoc]

def Seen (p : Steps X) (n i : Nat) (g : Goal) (s : World X) (get : Nat → X) :=
  ∀ l, needs n i g l → get l = word (publish p n) s l

theorem score {get : Nat → X} (hi : i ≤ n) (h : Seen p n i g s get) :
    total n i (s i) get = s n := by
  by_cases e : i = n
  · simp [total,e]
  have q := h n (required.mpr ⟨by omega,by omega,Ne.symm e,.inl rfl⟩)
  simpa [total,e,word,publish] using q

theorem correct {get : Nat → X} (hi : i ≤ n) (h : Seen p n i g s get)
    (hj : j ≤ n) (asked : g j) :
    decode p n i (s (i-1)) (s i) get j = Value p.delta s j := by
  have middle : ∀ l, l < n → needs n i g l → get l = word p.delta s l := by
    intro l small need
    simpa [word,publish,Nat.ne_of_lt small] using h l need
  unfold decode
  split
  next e => subst j; simp [Value,word];split <;> simp_all
  next ne =>
    split
    next e =>
      subst j
      rw [Value,ite_eq_left rfl]
      apply retreatTo
      intro l a b
      exact middle l (by omega) (required.mpr ⟨a,by omega,by omega,.inr (.inr (.inl ⟨by omega,asked⟩))⟩)
    next nz =>
      rw [Value,ite_eq_right nz]
      split
      next e =>
        subst j
        have q : get n = s n := by simpa [total,Ne.symm ne] using score p hi h
        rw [q,advanceTo (s:=s) p,show i+(n-1-i)=n-1 by omega,word]
        intro l a b
        exact middle l (by omega) (required.mpr ⟨by omega,by omega,by omega,.inr (.inr (.inr ⟨a,asked⟩))⟩)
      next e =>
        exact middle _ (by omega) (required.mpr ⟨by omega,hj,ne,.inr (.inl asked)⟩)

def join (g h : Goal) : Goal := fun j => g j || h j

theorem shared (n i : Nat) (g h : Goal) (l : Nat) :
    needs n i (join g h) l = (needs n i g l || needs n i h l) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true,required,join]
  grind

end Koto.KeelRead
