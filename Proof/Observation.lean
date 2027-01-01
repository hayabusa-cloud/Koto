import Std

/-! A local criterion for erasing bounded administrative work. A host
    event may arrive before normalization. Such an event must be matched
    immediately. At rank zero the two sides must agree on every offer. -/
namespace Koto.Observation

abbrev Action (X E : Type) := X → E → X → Prop

structure Machine (X E : Type) where
  silent : X → X → Prop
  act : Action X E

variable {X Y E : Type} {S : Machine X E} {T : Action Y E} {R : X → Y → Nat → Prop}

/-- A match includes the amount of administrative work still possible.
    All intermediate states stay related to the same target state. -/
structure Ranked (S : Machine X E) (T : Action Y E) (R : X → Y → Nat → Prop)
    (limit : Nat) : Prop where
  bound : ∀ {x y n}, R x y n → n ≤ limit
  decrease : ∀ {x y n u}, R x y n → S.silent x u → ∃ m, m < n ∧ R u y m
  progress : ∀ {x y n}, R x y (n+1) → ∃ u, S.silent x u
  forward : ∀ {x y n e u}, R x y n → S.act x e u → ∃ v m, T y e v ∧ R u v m
  backward : ∀ {x y e v}, R x y 0 → T y e v → ∃ u m, S.act x e u ∧ R u v m

inductive Delay (S : Machine X E) : X → Nat → X → Prop where
  | nil : Delay S x 0 x
  | cons : S.silent x u → Delay S u n v → Delay S x (n+1) v

/-- One visible step, possibly preceded by internal work. -/
inductive Weak (S : Machine X E) : Action X E where
  | act : S.act x e u → Weak S x e u
  | silent : S.silent x u → Weak S u e v → Weak S x e v

inductive Path (A : Action X E) : X → List E → X → Prop where
  | nil : Path A x [] x
  | cons : A x e u → Path A u es v → Path A x (e :: es) v

def Infinite (A : Action X E) (x : X) (events : Nat → E) : Prop :=
  ∃ states : Nat → X, states 0 = x ∧ ∀ i, A (states i) (events i) (states (i+1))

namespace Ranked
variable {limit n : Nat} {x x' : X} {y y' : Y} {e : E} {es : List E}
variable (h : Ranked S T R limit)
include h

theorem delayed (rel : R x y n) (d : Delay S x k x') :
    ∃ m, m + k ≤ n ∧ R x' y m := by
  induction d generalizing n with
  | nil => exact ⟨n,by omega,rel⟩
  | cons step _ ih =>
    obtain ⟨_,lt,next⟩ := h.decrease rel step
    obtain ⟨m,le,last⟩ := ih next
    exact ⟨m,by omega,last⟩

theorem bounded (rel : R x y n) (d : Delay S x k x') : k ≤ limit := by
  obtain ⟨_,le,_⟩ := h.delayed rel d
  have := h.bound rel
  omega

theorem no_divergence (rel : R x y n) (f : Nat → X) (start : f 0 = x) :
    ¬ ∀ i, S.silent (f i) (f (i+1)) := by
  intro steps
  have drop (i : Nat) : ∃ m, m + i ≤ n ∧ R (f i) y m := by
    induction i with
    | zero => exact ⟨n,by omega,by rw [start]; exact rel⟩
    | succ i ih =>
      obtain ⟨_,le,prev⟩ := ih
      obtain ⟨m,lt,next⟩ := h.decrease prev (steps i)
      exact ⟨m,by omega,next⟩
  obtain ⟨_,le,_⟩ := drop (n+1)
  omega

theorem project (rel : R x y n) (step : Weak S x e x') :
    ∃ v m, T y e v ∧ R x' v m := by
  induction step generalizing n with
  | act act => exact h.forward rel act
  | silent step _ ih =>
    obtain ⟨_,_,next⟩ := h.decrease rel step
    exact ih next

theorem lift (rel : R x y n) (step : T y e y') :
    ∃ u m, Weak S x e u ∧ R u y' m := by
  induction n using Nat.strongRecOn generalizing x with
  | ind n ih =>
    cases n with
    | zero =>
      obtain ⟨_,_,act,next⟩ := h.backward rel step
      exact ⟨_,_,.act act,next⟩
    | succ n =>
      obtain ⟨u,silent⟩ := h.progress rel
      obtain ⟨m,lt,next⟩ := h.decrease rel silent
      obtain ⟨_,_,act,last⟩ := ih m lt next
      exact ⟨_,_,.silent silent act,last⟩

theorem ready (rel : R x y n) : (∃ u, Weak S x e u) ↔ ∃ v, T y e v := by
  constructor
  · rintro ⟨_,step⟩
    obtain ⟨_,_,act,_⟩ := h.project rel step
    exact ⟨_,act⟩
  · rintro ⟨_,step⟩
    obtain ⟨_,_,act,_⟩ := h.lift rel step
    exact ⟨_,act⟩

theorem project_path (rel : R x y n) (path : Path (Weak S) x es x') :
    ∃ v m, Path T y es v ∧ R x' v m := by
  induction path generalizing y n with
  | nil => exact ⟨_,_,.nil,rel⟩
  | cons step _ ih =>
    obtain ⟨_,_,act,next⟩ := h.project rel step
    obtain ⟨_,_,tail,last⟩ := ih next
    exact ⟨_,_,.cons act tail,last⟩

theorem lift_path (rel : R x y n) (path : Path T y es y') :
    ∃ u m, Path (Weak S) x es u ∧ R u y' m := by
  induction path generalizing x n with
  | nil => exact ⟨_,_,.nil,rel⟩
  | cons step _ ih =>
    obtain ⟨_,_,act,next⟩ := h.lift rel step
    obtain ⟨_,_,tail,last⟩ := ih next
    exact ⟨_,_,.cons act tail,last⟩

omit h in
private theorem follow {A : Action X E} {B : Action Y E} {F : X → Y → Prop}
    (step : ∀ {x y e u}, F x y → A x e u → ∃ v, B y e v ∧ F u v)
    (rel : F x y) (run : Infinite A x events) : Infinite B y events := by
  obtain ⟨xs,rfl,steps⟩ := run
  let At := fun i => {v : Y // F (xs i) v}
  have next (i : Nat) (v : At i) : ∃ w : At (i+1), B v.val (events i) w.val := by
    obtain ⟨w,move,ok⟩ := step v.property (steps i)
    exact ⟨⟨w,ok⟩,move⟩
  let ys : ∀ i, At i := Nat.rec (motive := At) ⟨y,rel⟩ fun i v => (next i v).choose
  exact ⟨fun i => (ys i).val,rfl,fun i => (next i (ys i)).choose_spec⟩

/-- The same infinite stream has a single coherent run on each side.
    This does not assume finite branching or a fair scheduler. -/
theorem infinite (rel : R x y n) (events : Nat → E) :
    Infinite (Weak S) x events ↔ Infinite T y events := by
  constructor
  · apply follow (F := fun x y => ∃ m, R x y m) _ ⟨_,rel⟩
    rintro _ _ _ _ ⟨_,r⟩ step
    obtain ⟨v,m,move,next⟩ := h.project r step
    exact ⟨v,move,m,next⟩
  · apply follow (F := fun y x => ∃ m, R x y m) _ ⟨_,rel⟩
    rintro _ _ _ _ ⟨_,r⟩ step
    obtain ⟨u,m,move,next⟩ := h.lift r step
    exact ⟨u,move,m,next⟩

end Ranked
end Koto.Observation
