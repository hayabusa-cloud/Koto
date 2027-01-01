import Init

/-! Finite lower sets of a ranked dependency relation are exactly
the possible prefixes of an execution. Each effective step adds one
event. The event and site types need not be finite. -/
namespace Koto.RippleCut

variable {E : Type}
abbrev Seen (E : Type) := E → Prop
abbrev Edge (E : Type) := E → E → Prop

def empty : Seen E := fun _ => False
def insert (s : Seen E) (a : E) := fun b => b = a ∨ s b
def Sub (s t : Seen E) := ∀ e, s e → t e
def Closed (dep : Edge E) (s : Seen E) := ∀ a b, s b → dep a b → s a
def Ready (dep : Edge E) (s : Seen E) (b : E) :=
  ¬ s b ∧ ∀ a, dep a b → s a

variable (dep : Edge E)
inductive Steps : Seen E → List E → Seen E → Prop where
  | nil (s) : Steps s [] s
  | cons {s xs t a} : Ready dep s a → Steps (insert s a) xs t → Steps s (a::xs) t

variable {dep} {s t : Seen E} {xs : List E}

theorem append {u : Seen E} {ys} (l : Steps dep s xs t) (r : Steps dep t ys u) :
    Steps dep s (xs ++ ys) u := by
  induction l with
  | nil => exact r
  | cons e _ ih => exact .cons e (ih r)

theorem extend (cl : Closed dep s) {b} (r : Ready dep s b) : Closed dep (insert s b) := by
  rintro a j (rfl|p) e
  · exact .inr (r.2 a e)
  exact .inr (cl _ _ p e)

theorem closed (cl : Closed dep s) (r : Steps dep s xs t) : Closed dep t := by
  induction r with
  | nil => exact cl
  | cons e _ ih => exact ih (extend cl e)

theorem items (r : Steps dep s xs t) (a : E) :
    a ∈ xs ↔ t a ∧ ¬ s a := by
  induction r with
  | nil => simp
  | @cons s xs t b e r ih =>
    have sub (h : insert s b a) : t a := by
      clear ih
      suffices ∀ u v ys, Steps dep u ys v → u a → v a from this _ _ _ r h
      intro u v ys run
      induction run with
      | nil => exact id
      | cons _ _ next => exact fun g => next (.inr g)
    rw [List.mem_cons,ih]
    by_cases h : a = b
    · subst a
      simp [e.1,sub (.inl rfl)]
    simp [insert,h]

theorem once (r : Steps dep s xs t) : xs.Nodup := by
  induction r with
  | nil => exact .nil
  | cons e rest ih =>
    exact List.nodup_cons.mpr ⟨fun h => ((items rest _).mp h).2 (.inl rfl),ih⟩

theorem enabled (rank : E → Nat) (down : ∀ a b, dep a b → rank a < rank b)
    (cl : Closed dep t) (a : E) (want : t a) (wait : ¬ s a) :
    ∃ b, t b ∧ Ready dep s b := by
  classical
  by_cases h : ∀ j, dep j a → s j
  · exact ⟨a,want,wait,h⟩
  obtain ⟨j,f⟩ := Classical.not_forall.mp h
  have edge : dep j a := Classical.byContradiction fun n => f fun e => False.elim (n e)
  exact enabled rank down cl j (cl j a want edge) (fun m => f fun _ => m)
termination_by rank a
decreasing_by exact down _ _ edge

theorem complete {s : Seen E} {xs : List E} (rank : E → Nat) (down : ∀ a b, dep a b → rank a < rank b)
    (cl : Closed dep t) (sub : Sub s t) (covering : ∀ a, t a → ¬ s a → a ∈ xs) :
    ∃ order, Steps dep s order t := by
  classical
  by_cases done : ∀ a, t a → s a
  · have eq : s = t := funext fun a => propext ⟨sub a,done a⟩
    exact ⟨[],eq ▸ Steps.nil _⟩
  obtain ⟨j,f⟩ := Classical.not_forall.mp done
  have target : t j := Classical.byContradiction fun n => f fun e => False.elim (n e)
  obtain ⟨b,w,r⟩ := enabled rank down cl j target (s:=s) (fun h => f fun _ => h)
  have m := covering b w r.1
  have inc : Sub (insert s b) t := by
    rintro x (rfl|h)
    · exact w
    exact sub x h
  have tail : ∀ a, t a → ¬ insert s b a → a ∈ xs.erase b := by
    intro a goal absent
    rw [List.mem_erase_of_ne (show a ≠ b from fun h => absent (.inl h))]
    exact covering _ goal fun e => absent (.inr e)
  obtain ⟨o,g⟩ := complete rank down cl inc tail
  exact ⟨b::o,.cons r g⟩
termination_by xs.length
decreasing_by
  classical
  rw [List.length_erase_of_mem m]
  have := List.length_pos_of_mem m
  omega

end Koto.RippleCut
