import Proof.RoleImage

/-! A recursive call can push another strict frame on every visit. A return
    to the same focused term suffices to derive all finite role requests. -/
namespace Koto.RecursiveFunctions.Usage.Roles

private theorem plug_append (fs gs : Stack) (e : Term) :
    plug (fs ++ gs) e = plug fs (plug gs e) := by
  induction fs <;> simp_all [plug]

theorem Path.append (p : Path n e a u m) (q : Path n m b v z) :
    Path n e (a+b) (u++v) z := by
  induction p with
  | stop => simpa using q
  | step h _ ih => rw [Nat.add_assoc]; exact .step h (ih q)
  | call r fs _ ih => exact .call r fs (ih q)

private theorem liftMove (fs : Stack) (h : Move c e m) : Move c (plug fs e) (plug fs m) := by
  induction fs with
  | nil => exact h
  | cons f fs ih =>
    cases f with
    | function => exact .fn ih
    | argument _ v => exact .arg v ih
    | typeArgument => exact .typeFn ih

theorem Path.under (fs : Stack) (p : Path n e a u z) :
    Path n (plug fs e) a u (plug fs z) := by
  induction p with
  | stop => exact .stop
  | step h _ ih => exact .step (liftMove fs h) ih
  | call r gs _ ih =>
    rw [← plug_append]
    exact .call r _ (by rwa [plug_append])

theorem Path.of_value (p : Path n e a u z) (v : Value e) : a = 0 ∧ u = [] ∧ z = e := by
  cases p with
  | stop => exact ⟨rfl,rfl,rfl⟩
  | step h => exact False.elim (v.no_step h.step)
  | call r fs =>
    cases fs with
    | nil => cases v
    | cons f fs => cases f <;> cases v

/-- The last entry can be observed before an answer has been supplied. -/
theorem Path.offer {r : Fin n} (p : Path n e a (w ++ [r]) z) :
    ∃ b fs, Path n e b w (plug fs (request r)) := by
  generalize eq : w ++ [r] = u at p
  induction p generalizing w with
  | stop => simp at eq
  | step h _ ih =>
    obtain ⟨b,fs,t⟩ := ih eq
    exact ⟨_,fs,.step h t⟩
  | call j fs _ ih =>
    cases w with
    | nil =>
      simp at eq
      obtain ⟨rfl,_⟩ := eq
      exact ⟨_,fs,.stop⟩
    | cons i w =>
      obtain ⟨rfl,tail⟩ := List.cons.inj eq
      obtain ⟨b,gs,t⟩ := ih tail
      exact ⟨_,gs,.call i fs t⟩

theorem Path.prefix (p : Path n e a (u ++ v) z) : ∃ b m, Path n e b u m := by
  generalize eq : u ++ v = w at p
  induction p generalizing u with
  | stop => simp at eq; exact ⟨_,_,eq.1.symm ▸ Path.stop⟩
  | step h _ ih =>
    obtain ⟨_,_,t⟩ := ih eq
    exact ⟨_,_,.step h t⟩
  | call r fs _ ih =>
    cases u with
    | nil => exact ⟨_,_,.stop⟩
    | cons i u =>
      obtain ⟨rfl,tail⟩ := List.cons.inj eq
      obtain ⟨_,_,t⟩ := ih tail
      exact ⟨_,_,.call i fs t⟩

private theorem extension (a b : Nat) (le : a ≤ b) (n : Nat) (e : Term) :
    let p := observe n a e
    let q := observe n b e
    ∃ k v, Path n p.remaining k v q.remaining ∧ q.work = p.work+k ∧ q.word = p.word++v := by
  obtain ⟨extra,rfl⟩ := Nat.exists_eq_add_of_le le
  obtain ⟨cost,word,last⟩ := observe_add n a extra e
  exact ⟨_,_,last.symm ▸ (observe n extra (observe n a e).remaining).path,cost,word⟩

theorem Path.compare (p : Path n e a u m) (q : Path n e b v z) :
    (∃ k w, Path n m k w z ∧ b = a+k ∧ v = u++w) ∨
    (∃ k w, Path n z k w m ∧ a = b+k ∧ u = v++w) := by
  obtain ⟨i,rfl,rfl,rfl⟩ := p.found
  obtain ⟨j,rfl,rfl,rfl⟩ := q.found
  rcases Nat.le_total i j with le | le
  · exact .inl (extension i j le n e)
  · exact .inr (extension j i le n e)

/-- The code carries two words and their local source costs. A silent lap
    still consumes local work. The two words describe no normal return. -/
structure Cycle (α : Type) where
  stem : List α
  period : List α
  entryCalls : Nat
  lapCalls : Nat
  deriving DecidableEq, Repr

namespace Cycle

def word (c : Cycle α) : Nat → List α
  | 0 => c.stem
  | k+1 => c.word k ++ c.period

def covers (c : Cycle α) (w : List α) := ∃ k, w <+: c.word k

def Certifies (c : Cycle (Fin n)) (e : Term) : Prop :=
  0 < c.lapCalls + c.period.length ∧ ∃ focus fs,
    Path n e c.entryCalls c.stem focus ∧
    Path n focus c.lapCalls c.period (plug fs focus)

theorem Certifies.rounds {c : Cycle (Fin n)} (h : c.Certifies e) (k : Nat) :
    ∃ z, Path n e (c.entryCalls + k*c.lapCalls) (c.word k) z := by
  obtain ⟨_,focus,fs,entry,lap⟩ := h
  suffices ∃ gs, Path n e (c.entryCalls + k*c.lapCalls) (c.word k) (plug gs focus) from
    this.elim fun _ p => ⟨_,p⟩
  induction k with
  | zero => exact ⟨[],by simpa [word,plug] using entry⟩
  | succ k ih =>
    obtain ⟨gs,p⟩ := ih
    exact ⟨gs++fs,by rw [plug_append,Nat.succ_mul,← Nat.add_assoc,word]; exact p.append (lap.under gs)⟩

private theorem grows {c : Cycle (Fin n)} (h : c.Certifies e) (k : Nat) :
    k ≤ c.entryCalls + k*c.lapCalls + (c.word k).length := by
  have pos := h.1
  induction k with
  | zero => omega
  | succ k ih => rw [word,List.length_append,Nat.succ_mul]; omega

/-- Every finite path has a strictly longer certified extension. -/
theorem Certifies.extend {c : Cycle (Fin n)} (h : c.Certifies e) (p : Path n e a w z) :
    ∃ i b u m, Path n z b u m ∧ 0 < b + u.length ∧ w ++ u = c.word i := by
  let i := a + w.length + 1
  obtain ⟨m,q⟩ := h.rounds i
  have lt : a + w.length < c.entryCalls + i*c.lapCalls + (c.word i).length := grows h i
  rcases p.compare q with ⟨b,u,t,cost,word⟩ | ⟨b,u,_,cost,word⟩
  · refine ⟨i,b,u,m,t,?_,word.symm⟩
    rw [word,List.length_append] at lt
    omega
  · rw [word,List.length_append] at lt
    omega

theorem Certifies.exact {c : Cycle (Fin n)} (h : c.Certifies e) (w : List (Fin n)) :
    c.covers w ↔ ∃ a z, Path n e a w z := by
  constructor
  · rintro ⟨i,u,eq⟩
    obtain ⟨_,p⟩ := h.rounds i
    rw [← eq] at p
    exact p.prefix
  · rintro ⟨_,_,p⟩
    obtain ⟨i,_,u,_,_,_,eq⟩ := h.extend p
    exact ⟨i,u,eq⟩

theorem Certifies.pending {c : Cycle (Fin n)} (h : c.Certifies e) (p : Path n e a w z) :
    ¬ Value z := by
  intro v
  obtain ⟨_,_,_,_,q,lt,_⟩ := h.extend p
  obtain ⟨rfl,rfl,_⟩ := q.of_value v
  contradiction

/-- This conclusion concerns returns even for hosts that never answer.
    It does not promise that a particular request will receive an answer. -/
theorem Certifies.no_return {c : Cycle (Fin n)} (h : c.Certifies e)
    (d : Code (context n) atom) (ok : Valid scope d) (start : d.term = e)
    (vf : ∀ i, Value (f i)) (vx : Value x)
    (run : SourceRun k (e.sub (supply f x)) y) : ¬ Value y := by
  intro vy
  obtain ⟨_,_,p⟩ := discover e d ok start vf vx k run vy
  exact h.pending p .var

end Cycle
end Koto.RecursiveFunctions.Usage.Roles
