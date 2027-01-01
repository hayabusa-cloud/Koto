import Proof.Independent

/-! A service contract for two workers sharing actions. Use a common
    unit. The duration of a shared step includes the rendezvous itself. -/
namespace Koto.Independent

structure Service (A B : Type) where
  worker : A → Nat
  owner : B → Nat

abbrev Times := Nat × Nat

variable {A B R : Type} {signal : A → Option R} {cost : Service A B}

/-- A private action can start at the local clock. A joint action
    waits for both parties. The clocks include service already in flight. -/
def tick (signal : A → Option R) (cost : Service A B) (t : Times) : A ⊕ B → Times
  | .inr b => (t.1, t.2 + cost.owner b)
  | .inl a =>
    match signal a with
    | none => (t.1 + cost.worker a, t.2)
    | some _ =>
      let finish := max t.1 t.2 + cost.worker a
      (finish,finish)

def finish (signal : A → Option R) (cost : Service A B) (es : List (A ⊕ B)) (t : Times) :=
  es.foldl (tick signal cost) t

private theorem before_owner (m : Merge signal as (.inl b :: bs) es) (cost : Service A B)
    (t : Times) :
    ∃ rest, Merge signal as bs rest ∧
      finish signal cost es t = finish signal cost rest (tick signal cost t (.inr b)) := by
  generalize eq : Sum.inl b :: bs = os at m
  induction m generalizing t with
  | nil => contradiction
  | joint => cases eq
  | owner m =>
    cases eq
    exact ⟨_,m,rfl⟩
  | @worker a _ _ _ privateStep _ ih =>
    obtain ⟨rest,merged,same⟩ := ih (tick signal cost t (.inl a)) eq
    refine ⟨_,.worker privateStep merged,?_⟩
    simpa [finish,tick,privateStep] using same

theorem finish_unique (l : Merge signal as bs es) (r : Merge signal as bs fs)
    (cost : Service A B) (t : Times) :
    finish signal cost es t = finish signal cost fs t := by
  induction l generalizing fs t with
  | nil => cases r; rfl
  | owner _ ih =>
    obtain ⟨_,rest,same⟩ := before_owner r cost t
    exact (ih rest _).trans same.symm
  | @worker a as bs es privateStep m ih =>
    generalize eq : a :: as = xs at r
    have push (xs : List A) (os : List (B ⊕ R)) (events : List (A ⊕ B))
        (p : Merge signal xs os events) (head : a :: as = xs) (u : Times) :
        ∃ rest, Merge signal as os rest ∧
          finish signal cost events u = finish signal cost rest (tick signal cost u (.inl a)) := by
      clear eq r m ih
      induction p generalizing u with
      | nil => contradiction
      | joint h => cases head; simp_all
      | worker _ h => cases head; exact ⟨_,h,rfl⟩
      | @owner _ _ _ b _ step =>
        obtain ⟨_,rest,same⟩ := step head (tick signal cost u (.inr b))
        refine ⟨_,.owner rest,?_⟩
        simpa [finish,tick,privateStep] using same
    obtain ⟨_,rest,same⟩ := push _ _ _ r eq t
    exact (ih rest _).trans same.symm
  | joint h _ ih =>
    cases r with
    | joint _ tail => exact ih tail _
    | worker miss => simp_all

/-- A schedule selects a duration for each step, including any delay
    before service. The bounds are inclusive. -/
inductive Within (signal : A → Option R) (cost : Service A B) :
    Times → List (A ⊕ B) → Times → Prop where
  | nil : Within signal cost t [] t
  | cons : d ≤ (match e with | .inl a => cost.worker a | .inr b => cost.owner b) →
      Within signal cost (tick signal ⟨fun _ => d,fun _ => d⟩ t e) es u →
      Within signal cost t (e :: es) u

theorem attained (signal : A → Option R) (cost : Service A B) (es : List (A ⊕ B)) (t : Times) :
    Within signal cost t es (finish signal cost es t) := by
  induction es generalizing t with
  | nil => exact .nil
  | cons e es ih =>
    cases e with
    | inl a => exact .cons (Nat.le_refl (cost.worker a)) (ih _)
    | inr b => exact .cons (Nat.le_refl (cost.owner b)) (ih _)

theorem Within.bound (p : Within signal cost t es u) (le : t.1 ≤ v.1 ∧ t.2 ≤ v.2) :
    u.1 ≤ (finish signal cost es v).1 ∧ u.2 ≤ (finish signal cost es v).2 := by
  induction p generalizing v with
  | nil => exact le
  | @cons _ _ e _ _ h _ ih =>
    apply ih (v := tick signal cost v e)
    cases e with
    | inr => simp only [tick] at *; omega
    | inl a => cases hit : signal a <;> simp only [tick,hit] at * <;> omega

/-- Necessary as well as sufficient for a uniform deadline over all
    permitted schedules and every compatible order. -/
theorem deadline (m : Merge signal as bs es) (cost : Service A B) (t : Times) (limit : Nat) :
    (∀ fs u, Merge signal as bs fs → Within signal cost t fs u → max u.1 u.2 ≤ limit) ↔
      max (finish signal cost es t).1 (finish signal cost es t).2 ≤ limit := by
  constructor
  · intro h
    exact h es _ m (attained ..)
  · intro bound fs u order service
    rw [finish_unique m order] at bound
    have le := service.bound (v := t) ⟨Nat.le_refl _,Nat.le_refl _⟩
    omega

end Koto.Independent
