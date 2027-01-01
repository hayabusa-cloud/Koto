import Init

/-! A dependency-free maximality argument. No enumeration of the set
of cells or of the constraint family is assumed. -/
namespace Koto.Loom.Chain

abbrev Family (X : Type) := X → Prop

variable {X : Type}

def sub (p q : Family X) := ∀ x, p x → q x
def join (C : Family (Family X)) : Family X := fun x => ∃ p, C p ∧ p x
def line (C : Family (Family X)) := ∀ p q, C p → C q → sub p q ∨ sub q p

variable {p q r : Family X}

theorem trans (h : sub p q) (k : sub q r) : sub p r := fun x l => k x (h x l)
theorem equal (h : sub p q) (k : sub q p) : p = q :=
  funext fun x => propext ⟨h x,k x⟩

theorem into {C : Family (Family X)} (h : C p) : sub p (join C) :=
  fun _ l => ⟨p,h,l⟩

theorem upper {C : Family (Family X)} (h : ∀ p, C p → sub p q) : sub (join C) q := by
  rintro x ⟨p,hp,hx⟩
  exact h _ hp _ hx

variable (f : Family X → Family X)

inductive Iter : Family (Family X) where
  | start : Iter (fun _ => False)
  | next {p : Family X} : Iter p → Iter (f p)
  | limit (C : Family (Family X)) : line C → (∀ p, C p → Iter p) → Iter (join C)

def Closed (p : Family X) := ∀ q, Iter f q → sub q p → q = p ∨ sub (f q) p

variable {f} (inc : ∀ p, sub p (f p))

include inc in
theorem compare (k : Closed f p) (h : Iter f q) : sub q p ∨ sub (f p) q := by
  induction h with
  | start => exact .inl fun _ h => False.elim h
  | @next q a ih =>
    rcases ih with l|l
    · rcases k q a l with rfl|g
      · exact .inr fun _ t => t
      exact .inl g
    exact .inr (trans l (inc q))
  | limit C _ _ ih =>
    by_cases h : sub (f p) (join C)
    · exact .inr h
    exact .inl (upper fun r hr => (ih r hr).resolve_right fun k => h (trans k (into hr)))

include inc in
theorem closed (h : Iter f p) : Closed f p := by
  induction h with
  | start =>
    intro r _ l
    exact .inl (equal l fun _ k => False.elim k)
  | @next p _ ih =>
    intro r a l
    rcases compare inc ih a with g|g
    · right
      rcases ih r a g with rfl|k
      · exact fun _ t => t
      exact trans k (inc _)
    exact .inl (equal l g)
  | limit C _ _ ih =>
    intro r a l
    by_cases g : sub (join C) r
    · exact .inl (equal l g)
    right
    apply Classical.byContradiction
    intro bad
    apply g
    apply upper
    intro u b
    have hi := ih u b
    rcases compare inc hi a with k|k
    · rcases hi r a k with e|e
      · rw [e]
        exact fun _ t => t
      exact False.elim (bad (trans e (into b)))
    exact trans (inc u) k

include inc in
theorem fixed : ∃ p, Iter f p ∧ f p = p := by
  have h : line (Iter f) := by
    intro p q a b
    rcases compare inc (closed inc a) b with k|k
    · exact .inr k
    exact .inl (trans (inc p) k)
  have u := Iter.limit (Iter f) h (fun _ a => a)
  exact ⟨_,u,equal (into (.next u : Iter f _)) (inc _)⟩

end Koto.Loom.Chain
