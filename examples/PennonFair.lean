import PennonSolve

namespace Koto.Pennon
open Skiff
variable {E P : Type} {a : Plant E P} {u : Nat → Mark E} {seen : Nat → E → Mark E}

/-- A different, possibly delayed lower approximation at every worker.
No bound on propagation or the interval between polls. -/
structure Execution (a : Plant E P) (u : Nat → Mark E) (seen : Nat → E → Mark E) : Prop where
  start : u 0 = empty E
  truth : ∀ n i, Sub (seen n i) (u n)
  step : ∀ n, u (n+1) = u n ∨ ∃ i, a.ready i (seen n i) ∧ u (n+1) = add i (u n)

def Persistent (u : Nat → Mark E) (seen : Nat → E → Mark E) :=
  ∀ i j k, u k j → ∃ n, ∀ m, n ≤ m → seen m i j

def Service (a : Plant E P) (u : Nat → Mark E) (seen : Nat → E → Mark E) :=
  ∀ i n, (∀ m, n ≤ m → a.ready i (seen m i)) → ∃ k, u k i

theorem Execution.safe (r : Execution a u seen) (n) : a.Reach (u n) := by
  induction n with
  | zero => rw [r.start]; exact .stop _
  | succ n ih =>
    rcases r.step n with idle|⟨i,t,e⟩
    · rwa [idle]
    rw [e]; exact .more ih (a.mono (r.truth _ _) t)

theorem eventually {s : Mark E} (d : Persistent u seen) (i : E)
    (f : Small s) (h : ∀ j, s j → ∃ n, u n j) : ∃ n, ∀ m, n ≤ m → Sub s (seen m i) := by
  obtain ⟨l,c⟩ := f
  suffices t : ∀ xs : List E, ∃ n, ∀ m, n ≤ m → ∀ j ∈ xs, s j → seen m i j by
    obtain ⟨n,k⟩ := t l
    exact ⟨n,fun m e j a => k m e j (c _ a) a⟩
  intro xs
  induction xs with
  | nil => exact ⟨0,by simp⟩
  | cons j xs ih =>
    obtain ⟨n,k⟩ := ih
    by_cases e : s j
    · obtain ⟨b,t⟩ := h _ e
      obtain ⟨z,g⟩ := d i j b t
      refine ⟨max n z,?_⟩
      intro m l y jn a
      rcases List.mem_cons.mp jn with rfl|w
      · exact g m (by omega)
      exact k m (by omega) _ w a
    exact ⟨n,fun m l y jn a => k m l _ ((List.mem_cons.mp jn).resolve_left
      fun eq => e (eq ▸ a)) a⟩

theorem fair (r : Execution a u seen) (d : Persistent u seen) (s : Service a u seen)
    (i : E) : (∃ n, u n i) ↔ ∃ v, a.Reach v ∧ v i := by
  constructor
  · exact fun ⟨n,h⟩ => ⟨_,r.safe n,h⟩
  rintro ⟨v,g,t⟩
  suffices h : Small v ∧ ∀ j, v j → ∃ n, u n j from h.2 i t
  clear t
  induction g with
  | stop => exact ⟨⟨[],fun _ h => h.elim⟩,fun _ h => h.elim⟩
  | @more v j _ b ih =>
    obtain ⟨n,k⟩ := eventually d j ih.1 ih.2
    obtain ⟨l,c⟩ := ih.1
    refine ⟨⟨j::l,fun x y => List.mem_cons.mpr (Or.imp id (c x) y)⟩,?_⟩
    rintro x (rfl|h)
    · exact s _ n fun m p => a.mono (k m p) b
    exact ih.2 _ h

end Koto.Pennon
