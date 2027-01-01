import MovingNeeds

/-! A single free register carries an occupant between deposits. The
successor's old value is known at a successful compare-and-swap. A
preview is an input whose eventual sampled value is guaranteed early. -/
namespace Koto.MovingDelay
open MovingNeeds
variable {A B V W Z : Type} (f : B → (A → V) → W) (seen : B → Grant A)

def Early (a : A) := ∃ b, Need (f b) a ∧ ¬ seen b a

def Feasible (pre : Grant A) := ∀ b, Reads (f b) (fun a => pre a ∨ seen b a)

theorem minimum (locality : ∀ b, Local (f b)) (pre : Grant A) :
    Feasible f seen pre ↔ ∀ a, Early f seen a → pre a := by
  constructor
  · rintro h a ⟨b,m,late⟩
    exact (necessary (h b) a m).resolve_right late
  intro h b
  apply (principal (locality b) _).mpr
  intro a need
  by_cases e : seen b a
  · exact .inr e
  exact .inl (h a ⟨b,need,e⟩)

theorem compose (g : B → (A → V) → Z) (a : A) :
    Early (fun b u => (f b u,g b u)) seen a ↔ Early f seen a ∨ Early g seen a := by
  simp only [Early,pair,or_and_right,exists_or]

def mask (r : Grant A) [DecidablePred r] (u : A → V) := fun a => if r a then some (u a) else none

def emit (defaultValue : V) (b : B) (input : A → Option V) :=
  f b fun a => (input a).getD defaultValue

variable (pre : Grant A) [DecidablePred pre] [∀ b, DecidablePred (seen b)]

def observe (b : B) (u : A → V) :=
  mask (fun a => pre a ∨ seen b a) u

def Implements (run : B → (A → Option V) → W) :=
  ∀ b u, run b (observe seen pre b u) = f b u

theorem sound (ok : Feasible f seen pre) (v : V) :
    Implements f seen pre (emit f v) := by
  intro b u
  apply ok b
  intro a has
  simp [observe,mask,has]

theorem converse (run : B → (A → Option V) → W)
    (ok : Implements f seen pre run) : Feasible f seen pre := by
  intro b u v agree
  have eq : observe seen pre b u = observe seen pre b v := by
    funext a
    unfold observe mask
    split
    next h => rw [agree a h]
    rfl
  rw [← ok b u,← ok b v,eq]

theorem compiler (locality : ∀ b, Local (f b)) (v : V) :
    (∃ run, Implements f seen pre run) ↔
      (∀ a, Early f seen a → pre a) ∧ Implements f seen pre (emit f v) := by
  constructor
  · rintro ⟨run,h⟩
    have e := converse f seen pre run h
    exact ⟨(minimum f seen locality pre).mp e,sound f seen pre e v⟩
  exact fun h => ⟨_,h.2⟩

omit [∀ b, DecidablePred (seen b)] in
/-- Compare arbitrary schedules by the communication every expression
requires. An input seen for one extra deposit matters exactly when a
projection can be written at that deposit. -/
theorem dominance {other : B → Grant A} {v w : V} (distinct : v ≠ w) :
    (∀ b a, seen b a → other b a) ↔
      ∀ g : B → (A → V) → V, Feasible g seen (fun _ => False) →
        Feasible g other (fun _ => False) := by
  classical
  constructor
  · intro sub g h b u z e
    exact h b u z fun a ha => e a (ha.imp id (sub b a))
  intro all b a has
  let g : B → (A → V) → V := fun x u => if x = b then u a else v
  have ok : Feasible g seen (fun _ => False) := by
    intro x u z h
    by_cases e : x = b
    · subst x; simpa [g] using h a (.inr has)
    simp [g,e]
  have need : Need (g b) a := by
    refine ⟨fun _ => v,fun i => if i = a then w else v,?_,?_⟩
    · exact fun i ne => (ite_eq_right ne).symm
    simpa [g] using distinct
  exact (necessary (all g ok b) a need).resolve_left id

end Koto.MovingDelay
