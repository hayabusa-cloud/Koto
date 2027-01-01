import SoundingConflict

namespace Koto.Sounding
namespace Needle
variable {Q V C M : Type} {n : Nat}

/-- A hidden word and an immutable bit. Matching the next letter
silently consumes it. A mismatch reveals the bit. -/
abbrev State (Q : Type) := List Q × Bool

def start : (n : Nat) → Index Q n → State Q
  | 0, b => ([],b)
  | n+1, (q,i) => (q :: (start n i).1, (start n i).2)

theorem distinct {i j : Index Q n} (h : start n i = start n j) : i = j := by
  induction n with
  | zero => exact congrArg Prod.snd h
  | succ n ih =>
    obtain ⟨q,i⟩ := i
    obtain ⟨r,j⟩ := j
    simp only [start,Prod.mk.injEq,List.cons.injEq] at h
    have e := ih (i:=i) (j:=j) (Prod.ext h.1.2 h.2)
    exact Prod.ext h.1.1 e

variable [DecidableEq Q]

def sensor : Game (State Q) Q (Option Bool) where
  due := Prod.snd
  step x q r y :=
    r = (if x.1.head? = some q then none else some x.2) ∧ y = (x.1.tail,x.2)
  total x q := ⟨_,_,rfl,rfl⟩
  keep := by rintro _ _ _ _ ⟨_,rfl⟩; rfl

theorem worst : Conflict (sensor (Q:=Q)) n (start n) := by
  induction n with
  | zero => intro b; rfl
  | succ n ih =>
    refine fun q => ⟨none,start n,ih,fun i => ?_⟩
    exact ⟨by simp [start],rfl⟩

def avoid : (n : Nat) → Index Q n → Code Q (Option Bool)
  | 0, b => .give (!b)
  | n+1, (q,i) => .ask q fun
    | .some b => .give b
    | .none => avoid n i

omit [DecidableEq Q] in
theorem fits (i : Index Q n) : Fits n (avoid n i) := by
  induction n with
  | zero => exact True.intro
  | succ n ih =>
    obtain ⟨q,i⟩ := i
    intro r
    cases r with
    | none => exact ih i
    | some b => change Fits n (.give b : Code Q (Option Bool)); cases n <;> trivial

theorem avoids {i j : Index Q n} (ne : j ≠ i) : Safe sensor (avoid n i) (start n j) := by
  induction n with
  | zero =>
    change Bool at i j
    change j = !i
    cases i <;> cases j <;> simp_all
  | succ n ih =>
    obtain ⟨q,i⟩ := i
    obtain ⟨p,j⟩ := j
    rintro r y ⟨eq,rfl⟩
    by_cases e : p = q
    · subst p
      have a : r = none := by simpa [start] using eq
      rw [a]
      exact ih (i:=i) (j:=j) (fun k => ne (congrArg (fun l => (q,l)) k))
    have a : r = some (start n j).2 := by simpa [start,e] using eq
    rw [a]
    rfl

def domain (n : Nat) (p : Index Q n → Prop) : State Q → Prop :=
  fun x => ∃ i, p i ∧ start n i = x

/-- Every proper subfamily works. The full family fails. -/
theorem sharp [Nonempty Q] (p : Index Q n → Prop) :
    Win sensor n (domain n p) ↔ ∃ i, ¬ p i := by
  constructor
  · intro w
    apply Classical.byContradiction
    intro h
    exact worst.refute (fun i => ⟨i,Classical.byContradiction (fun no => h ⟨i,no⟩),rfl⟩) w
  rintro ⟨i,no⟩
  refine ⟨avoid n i,fits i,?_⟩
  rintro _ ⟨j,h,rfl⟩
  exact avoids (fun e => no (e ▸ h))

/-- Each context names a hyperedge by listing its vertices with
possible repetitions. A sender sees just the vertex. -/
theorem universal [Nonempty Q] (edge : C → Index Q n → V) (word : V → M) :
    (∀ c m, Win sensor n (domain n (fun i => word (edge c i) = m))) ↔
      ∀ c, ∃ i j, word (edge c i) ≠ word (edge c j) := by
  classical
  have inhabited (d : Nat) : Nonempty (Index Q d) := by
    induction d with
    | zero => exact ⟨true⟩
    | succ d ih => exact ⟨(Classical.ofNonempty,Classical.choice ih)⟩
  constructor
  · intro w c
    let j := Classical.choice (inhabited n)
    obtain ⟨i,k⟩ := (sharp _).mp (w c (word (edge c j)))
    exact ⟨i,j,k⟩
  intro h c m
  obtain ⟨i,j,d⟩ := h c
  apply (sharp _).mpr
  by_cases a : word (edge c i) = m
  · exact ⟨j,fun b => d (a.trans b.symm)⟩
  exact ⟨i,a⟩

end Needle
end Koto.Sounding
