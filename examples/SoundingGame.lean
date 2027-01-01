/-! A handoff must retain enough information to settle a pending
Boolean action. The answer remains fixed through all permitted changes.
The worker sees a reply, never the chosen successor. -/
namespace Koto.Sounding

variable {X Q R : Type}

structure Game (X Q R : Type) where
  due : X → Bool
  step : X → Q → R → X → Prop
  total : ∀ x q, ∃ r y, step x q r y
  keep : ∀ {x q r y}, step x q r y → due y = due x

inductive Code (Q R : Type) where
  | give (b : Bool)
  | ask (q : Q) (next : R → Code Q R)

def Fits : Nat → Code Q R → Prop
  | _, .give _ => True
  | 0, .ask _ _ => False
  | n+1, .ask _ k => ∀ r, Fits n (k r)

def Safe (g : Game X Q R) : Code Q R → X → Prop
  | .give b, x => g.due x = b
  | .ask q k, x => ∀ r y, g.step x q r y → Safe g (k r) y

def Win (g : Game X Q R) (n : Nat) (B : X → Prop) :=
  ∃ p : Code Q R, Fits n p ∧ ∀ x, B x → Safe g p x

def after (g : Game X Q R) (B : X → Prop) (q : Q) (r : R) :=
  fun y => ∃ x, B x ∧ g.step x q r y

def Uniform (g : Game X Q R) (B : X → Prop) :=
  ∃ b, ∀ x, B x → g.due x = b

variable {g : Game X Q R} {n : Nat} {B D : X → Prop}

theorem Win.smaller (w : Win g n B) (inc : ∀ x, D x → B x) : Win g n D := by
  obtain ⟨p,k,t⟩ := w
  exact ⟨p,k,fun x h => t x (inc x h)⟩

theorem give (u : Uniform g B) : Win g n B := by
  obtain ⟨b,h⟩ := u
  exact ⟨.give b,by cases n <;> trivial,h⟩

theorem zero : Win g 0 B ↔ Uniform g B := by
  refine ⟨?_,give⟩
  rintro ⟨p,f,s⟩
  cases p with
  | give b => exact ⟨b,s⟩
  | ask => exact False.elim f

theorem askIff {q : Q} {k : R → Code Q R} :
    (∀ x, B x → Safe g (.ask q k) x) ↔
      ∀ r y, after g B q r y → Safe g (k r) y := by
  constructor
  · rintro h r y ⟨x,b,e⟩
    exact h x b r y e
  exact fun h x b r y e => h r y ⟨x,b,e⟩

theorem round : Win g (n+1) B ↔ Uniform g B ∨ ∃ q, ∀ r, Win g n (after g B q r) := by
  constructor
  · rintro ⟨p,f,s⟩
    cases p with
    | give b => exact .inl ⟨b,s⟩
    | ask q k => exact .inr ⟨q,fun r => ⟨k r,f r,askIff.mp s r⟩⟩
  rintro (u|⟨q,w⟩)
  · exact give u
  exact ⟨.ask q (fun r => Classical.choose (w r)),
    fun r => (Classical.choose_spec (w r)).1,
    askIff.mpr (fun r => (Classical.choose_spec (w r)).2)⟩

theorem split : ¬ Uniform g B ↔ ∀ b, ∃ x, B x ∧ g.due x = b := by
  constructor
  · intro u b
    apply Classical.byContradiction
    intro h
    refine u ⟨!b,fun x k => ?_⟩
    have t : g.due x ≠ b := fun e => h ⟨x,k,e⟩
    cases b <;> cases a : g.due x <;> simp_all
  rintro h ⟨b,u⟩
  obtain ⟨x,k,e⟩ := h (!b)
  have t := e.symm.trans (u x k)
  cases b <;> contradiction

/-- An actual run, counting only questions. -/
inductive Run (g : Game X Q R) : X → Code Q R → X → Bool → Nat → Prop
  | done (x b) : Run g x (.give b) x b 0
  | step {x y z q r k b t} : g.step x q r y → Run g y (k r) z b t →
      Run g x (.ask q k) z b (t+1)

theorem runs {p : Code Q R} (f : Fits n p) (x : X) :
    ∃ y b t, Run g x p y b t ∧ t ≤ n := by
  induction p generalizing x n with
  | give b => exact ⟨x,b,0,.done _ _,Nat.zero_le _⟩
  | ask q k ih =>
    cases n with
    | zero => exact False.elim f
    | succ n =>
      obtain ⟨r,y,e⟩ := g.total x q
      obtain ⟨z,b,t,H,l⟩ := ih r (f r) y
      exact ⟨z,b,t+1,.step e H,Nat.succ_le_succ l⟩

theorem Run.exact {p : Code Q R} {x y : X} {b : Bool} {t : Nat}
    (a : Run g x p y b t) (s : Safe g p x) (f : Fits n p) :
    b = g.due x ∧ t ≤ n := by
  induction a generalizing n with
  | done => exact ⟨Eq.symm s,Nat.zero_le _⟩
  | @step x y z q r k b t e _ ih =>
    cases n with
    | zero => exact False.elim f
    | succ n =>
      obtain ⟨u,v⟩ := ih (s r y e) (f r)
      exact ⟨u.trans (g.keep e),Nat.succ_le_succ v⟩

end Koto.Sounding
