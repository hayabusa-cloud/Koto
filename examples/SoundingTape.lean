import SoundingColumns

namespace Koto.Sounding

inductive Instr (Q : Type) where
  | give (b : Bool)
  | ask (q : Q) (stride : Nat)
deriving Repr

def size (m : Nat) : Nat → Nat
  | 0 => 1
  | n+1 => size m n * m + 1

variable {Q X : Type} {m n pc : Nat}

/-- Preorder layout. A short branch leaves unused cells. The stride
is a staging constant stored in the question instruction. -/
def atPC : Nat → Code Q (Fin m) → Nat → Instr Q
  | _, .give b, _ => .give b
  | 0, .ask _ _, _ => .give false
  | n+1, .ask q _, 0 => .ask q (size m n)
  | n+1, .ask _ k, i+1 =>
    let s := size m n
    if h : i/s < m then atPC n (k ⟨i/s,h⟩) (i%s) else .give false

def emit (n : Nat) (p : Code Q (Fin m)) :=
  Array.ofFn fun i : Fin (size m n) => atPC n p i.val

def Located (t : Array (Instr Q)) (pc n : Nat) (p : Code Q (Fin m)) :=
  ∀ i, i < size m n → t[pc+i]? = some (atPC n p i)

theorem sizePos (m n : Nat) : 0 < size m n := by
  cases n <;> simp [size]

theorem emitted (p : Code Q (Fin m)) : Located (emit n p) 0 n p := by
  intro i h
  simp [emit,h]

def offset (pc stride : Nat) (r : Fin m) := pc + 1 + stride * r.val

variable {t : Array (Instr Q)} {q : Q} {k : Fin m → Code Q (Fin m)} {b : Bool}

theorem headGive (l : Located t pc n (.give b : Code Q (Fin m))) :
    t[pc]? = some (.give b) := by
  have h := l 0 (sizePos _ _)
  cases n <;> simpa [atPC] using h

theorem headAsk (l : Located t pc (n+1) (.ask q k)) :
    t[pc]? = some (.ask q (size m n)) := by
  simpa [atPC] using l 0 (sizePos _ _)

theorem child (l : Located t pc (n+1) (.ask q k)) (r : Fin m) :
    Located t (offset pc (size m n) r) n (k r) := by
  intro i hi
  have room := Nat.mul_le_mul_left (size m n) r.isLt
  rw [Nat.mul_succ] at room
  have h := l (i + size m n * r.val + 1) (by rw [size]; omega)
  have div : (i + size m n * r.val) / size m n = r.val := by
    rw [Nat.add_mul_div_left _ _ (sizePos _ _),Nat.div_eq_of_lt hi,Nat.zero_add]
  have e : offset pc (size m n) r + i = pc + (i + size m n * r.val + 1) := by
    unfold offset
    omega
  rw [e,h]
  simp [atPC,div,r.isLt,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hi]

/-- The observable trace includes every question and response.
Administrative actions and byte transport are outside the model. -/
inductive Trace (g : Game X Q (Fin m)) :
    X → Code Q (Fin m) → List (Q × Fin m) → X → Bool → Prop
  | stop (x b) : Trace g x (.give b) [] x b
  | ask {x y z q r k w b} : g.step x q r y → Trace g y (k r) w z b →
      Trace g x (.ask q k) ((q,r)::w) z b

/-- Handwritten indexed machine. Its state holds the program counter.
Every instruction fetch costs one, including the final reply. -/
inductive Direct (g : Game X Q (Fin m)) (t : Array (Instr Q)) :
    X → Nat → List (Q × Fin m) → X → Bool → Nat → Prop
  | stop {x b pc} : t[pc]? = some (.give b) → Direct g t x pc [] x b 1
  | ask {x y z q r pc s w b cost} : t[pc]? = some (.ask q s) → g.step x q r y →
      Direct g t y (offset pc s r) w z b cost →
      Direct g t x pc ((q,r)::w) z b (cost+1)

variable {g : Game X Q (Fin m)} {x y : X} {p : Code Q (Fin m)}
  {w : List (Q × Fin m)} {cost : Nat}

theorem Trace.run (h : Trace g x p w y b) : Run g x p y b w.length := by
  induction h with
  | stop => exact .done _ _
  | ask e _ ih => exact .step e ih

theorem Run.trace {count : Nat} (h : Run g x p y b count) :
    ∃ w, Trace g x p w y b ∧ w.length = count := by
  induction h with
  | done => exact ⟨[],.stop _ _,rfl⟩
  | step e _ ih =>
    obtain ⟨w,t,rfl⟩ := ih
    exact ⟨_,.ask e t,rfl⟩

theorem Trace.lower (h : Trace g x p w y b) (v : Fits n p) (l : Located t pc n p) :
    Direct g t x pc w y b (w.length+1) := by
  induction h generalizing pc n with
  | stop => exact .stop (headGive l)
  | @ask x y z q r k w b e _ ih =>
    cases n with
    | zero => exact False.elim v
    | succ n => exact .ask (headAsk l) e (ih (v r) (child l r))

theorem Direct.raise (h : Direct g t x pc w y b cost) (v : Fits n p) (l : Located t pc n p) :
    Trace g x p w y b ∧ cost = w.length+1 := by
  induction h generalizing n p with
  | stop a =>
    cases p with
    | give b =>
      rw [headGive l] at a
      cases a
      exact ⟨.stop _ _,rfl⟩
    | ask =>
      cases n with
      | zero => exact False.elim v
      | succ => rw [headAsk l] at a; cases a
  | @ask x y z q r pc s w b c a e _ ih =>
    cases p with
    | give => rw [headGive l] at a; cases a
    | ask j k =>
      cases n with
      | zero => exact False.elim v
      | succ n =>
        rw [headAsk l] at a
        cases a
        obtain ⟨h,rfl⟩ := ih (v r) (child l r)
        exact ⟨.ask e h,rfl⟩

theorem exactCost (v : Fits n p) :
    Direct g (emit n p) x 0 w y b cost ↔ Trace g x p w y b ∧ cost = w.length+1 :=
  ⟨fun h => h.raise v (emitted p),fun ⟨h,e⟩ => e.symm ▸ h.lower v (emitted p)⟩

end Koto.Sounding
