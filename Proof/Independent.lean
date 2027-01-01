import Std

/-! Two local histories need an order only at their shared actions.
    A shared action carries its private reply at the worker. The owner
    sees only its name. A prefix may stop between any two actions. -/
namespace Koto.Independent

variable {A B R : Type} {signal : A → Option R}

inductive Merge (signal : A → Option R) :
    List A → List (B ⊕ R) → List (A ⊕ B) → Prop where
  | nil : Merge signal [] [] []
  | worker : signal a = none → Merge signal as bs es →
      Merge signal (a :: as) bs (.inl a :: es)
  | owner : Merge signal as bs es → Merge signal as (.inl b :: bs) (.inr b :: es)
  | joint : signal a = some r → Merge signal as bs es →
      Merge signal (a :: as) (.inr r :: bs) (.inl a :: es)

def actions (es : List (A ⊕ B)) := es.filterMap Sum.getLeft?
def reports (signal : A → Option R) (es : List (A ⊕ B)) :=
  es.filterMap fun
    | .inl a => (signal a).map Sum.inr
    | .inr b => some (.inl b)

theorem projections (signal : A → Option R) (es : List (A ⊕ B)) :
    Merge signal (actions es) (reports signal es) es := by
  induction es with
  | nil => exact .nil
  | cons e es ih =>
    cases e with
    | inr => exact .owner ih
    | inl a =>
      cases h : signal a with
      | none => simpa [actions,reports,h] using Merge.worker h ih
      | some r => simpa [actions,reports,h] using Merge.joint h ih

theorem Merge.unique (m : Merge signal as bs es) :
    actions es = as ∧ reports signal es = bs := by
  induction m with
  | nil => exact ⟨rfl,rfl⟩
  | worker h _ ih | joint h _ ih =>
    simp [actions,reports] at ih
    simp [actions,reports,h,ih]
  | owner _ ih => exact ⟨ih.1,congrArg (List.cons _) ih.2⟩

/-- No matching of clocks, private data, or counts of private steps. -/
theorem compatible (signal : A → Option R) (as : List A) (bs : List (B ⊕ R)) :
    (∃ es, Merge signal as bs es) ↔ as.filterMap signal = bs.filterMap Sum.getRight? := by
  constructor
  · rintro ⟨_,m⟩
    induction m with
    | nil => rfl
    | worker h _ ih | joint h _ ih => simp [h,ih]
    | owner _ ih => exact ih
  · induction as generalizing bs with
    | nil =>
      induction bs with
      | nil => exact fun _ => ⟨_,.nil⟩
      | cons b bs ih =>
        cases b with
        | inr => simp
        | inl => exact fun eq => let ⟨_,m⟩ := ih eq; ⟨_,.owner m⟩
    | cons a as ih =>
      cases h : signal a with
      | none =>
        simp only [List.filterMap_cons,h]
        exact fun eq => let ⟨_,m⟩ := ih _ eq; ⟨_,.worker h m⟩
      | some r =>
        induction bs with
        | nil => simp [h]
        | cons b bs jh =>
          cases b with
          | inl => exact fun eq => let ⟨_,m⟩ := jh eq; ⟨_,.owner m⟩
          | inr =>
            simp only [List.filterMap_cons,h,Sum.getRight?,List.cons.injEq]
            rintro ⟨rfl,eq⟩
            obtain ⟨_,m⟩ := ih bs eq
            exact ⟨_,.joint h m⟩

def run (step : S → A → Option S) : S → List A → Option S
  | x, [] => some x
  | x, a :: as => (step x a).bind fun y => run step y as

theorem run_append (step : S → A → Option S) (x : S) (as tail : List A) :
    run step x (as ++ tail) = (run step x as).bind (fun y => run step y tail) := by
  induction as generalizing x with
  | nil => rfl
  | cons a as ih =>
    simp only [List.cons_append,run]
    cases step x a <;> simp [ih]

/-- This criterion can be checked from each received prefix independently. -/
theorem Merge.run_iff {X U V : Type}
    {step : X → (A ⊕ B) → Option X} {left : U → A → Option U}
    {right : V → (B ⊕ R) → Option V} {view : X → U × V}
    (one : ∀ x e u v,
      (∃ y, step x e = some y ∧ view y = (u,v)) ↔
        run left (view x).1 (actions [e]) = some u ∧
        run right (view x).2 (reports signal [e]) = some v)
    (m : Merge signal as bs es) (x : X) (u : U) (v : V) :
    (∃ y, run step x es = some y ∧ view y = (u,v)) ↔
      run left (view x).1 as = some u ∧ run right (view x).2 bs = some v := by
  obtain ⟨rfl,rfl⟩ := m.unique
  clear m
  induction es generalizing x with
  | nil => simp [actions,reports,run,Prod.ext_iff]
  | cons e es ih =>
    rw [show actions (e :: es) = actions [e] ++ actions es by
          unfold actions; rw [← List.filterMap_append]; rfl,
        show reports signal (e :: es) = reports signal [e] ++ reports signal es by
          unfold reports; rw [← List.filterMap_append]; rfl,
        run_append,run_append,run]
    simp only [Option.bind_eq_some_iff]
    constructor
    · rintro ⟨y,⟨z,first,tail⟩,eq⟩
      obtain ⟨l,r⟩ := (one x e (view z).1 (view z).2).mp ⟨z,first,rfl⟩
      obtain ⟨a,b⟩ := (ih z).mp ⟨y,tail,eq⟩
      exact ⟨⟨_,l,a⟩,_,r,b⟩
    · rintro ⟨⟨i,l,a⟩,j,r,b⟩
      obtain ⟨z,first,same⟩ := (one x e i j).mpr ⟨l,r⟩
      obtain ⟨y,tail,eq⟩ := (ih z).mpr (by rw [same]; exact ⟨a,b⟩)
      exact ⟨y,⟨z,first,tail⟩,eq⟩

end Koto.Independent
