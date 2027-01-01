import Proof.KernelBind

/-! Hiding internal reductions in the general evaluator while keeping every
    external command. Host events may occur between any two reductions. -/
namespace Koto.Kernel.Internal

variable {V W : Type} {P : Program V} {g : Gate V W} {loans : Lifetime.Loans}
  {x y z : Node V W}

def visible : List (Label V W) → List (Label V W)
  | [] => []
  | .silent :: cs => visible cs
  | c :: cs => c :: visible cs

private theorem append (as bs : List (Label V W)) :
    visible (as ++ bs) = visible as ++ visible bs := by
  induction as with
  | nil => rfl
  | cons c cs ih => cases c <;> simp [visible,ih]

theorem unchanged (step : advance P g loans x .silent = some y) :
    x.time = y.time ∧ x.host = y.host := by
  obtain ⟨f,t,h⟩ := x
  cases f with
  | parked => contradiction
  | active p =>
    cases obs : inspect P p <;> simp [advance,obs] at step
    subst y
    exact ⟨rfl,rfl⟩

/-- Only an owner event can overtake an enabled silent step. It updates
    the same ledger on either route, without consulting the focused code. -/
theorem diamond (step : advance P g loans x .silent = some y)
    (other : advance P g loans x c = some z) :
    (c = .silent ∧ z = y) ∨
      ∃ w, advance P g loans y c = some w ∧ advance P g loans z .silent = some w := by
  obtain ⟨f,t,h⟩ := x
  cases f with
  | parked => contradiction
  | active p =>
    cases obs : inspect P p <;> simp [advance,obs] at step
    subst y
    cases c with
    | silent => exact .inl ⟨rfl,Option.some.inj (other.symm.trans (by simp [advance,obs]))⟩
    | resume => contradiction
    | save => simp [advance,obs] at other
    | io e =>
      cases e with
      | poll => simp [advance,obs] at other
      | host e =>
        simp only [advance,Option.map_eq_some_iff] at other
        obtain ⟨k,hk,rfl⟩ := other
        exact .inr ⟨_,by rw [advance,hk]; rfl,by simp [advance,obs]⟩

theorem slide (step : advance P g loans x .silent = some y)
    (run : execute P g loans x cs = some z) :
    ∃ ds w, execute P g loans y ds = some w ∧ visible ds = visible cs ∧
      (z = w ∨ advance P g loans z .silent = some w) := by
  induction cs generalizing x y with
  | nil =>
    rw [execute,Option.some.injEq] at run
    subst z
    exact ⟨[],y,rfl,rfl,.inr step⟩
  | cons c cs ih =>
    rw [execute,Option.bind_eq_some_iff] at run
    obtain ⟨u,act,rest⟩ := run
    rcases diamond step act with ⟨rfl,rfl⟩ | ⟨v,first,second⟩
    · exact ⟨cs,z,rest,rfl,.inl rfl⟩
    obtain ⟨ds,w,ran,same,last⟩ := ih second rest
    exact ⟨c::ds,w,by rw [execute,first]; exact ran,
      by cases c <;> simp [visible,same],last⟩

def May (P : Program V) (g : Gate V W) (loans : Lifetime.Loans)
    (A : Node V W → Prop) (x : Node V W) (word : List (Label V W)) :=
  ∃ cs z, execute P g loans x cs = some z ∧ visible cs = word ∧ A z

def Recovers (P : Program V) (g : Gate V W) (loans : Lifetime.Loans)
    (A : Node V W → Prop) :=
  ∀ x y, advance P g loans x .silent = some y → A x → May P g loans A y []

variable {A : Node V W → Prop}

theorem weak_step (recover : Recovers P g loans A)
    (step : advance P g loans x .silent = some y) (word : List (Label V W)) :
    May P g loans A x word ↔ May P g loans A y word := by
  constructor
  · rintro ⟨cs,z,run,rfl,holds⟩
    obtain ⟨ds,w,exec,eq,last⟩ := slide step run
    rcases last with rfl | free
    · exact ⟨ds,z,exec,eq,holds⟩
    obtain ⟨tail,u,back,empty,ok⟩ := recover z w free holds
    refine ⟨ds ++ tail,u,?_,by rw [append,eq,empty,List.append_nil],ok⟩
    rw [Relational.Sequencing.append_run,exec]
    exact back
  · rintro ⟨ds,w,run,rfl,ok⟩
    exact ⟨.silent::ds,w,by rw [execute,step]; exact run,rfl,ok⟩

/-- Whether an observation survives erasure on all histories is decided
    by a recovery obligation on individual internal steps. -/
theorem recovery_iff :
    Recovers P g loans A ↔
    ∀ x y, advance P g loans x .silent = some y →
      ∀ word, May P g loans A x word ↔ May P g loans A y word := by
  refine ⟨fun h _ _ => weak_step h,?_⟩
  intro same x y step ok
  exact (same x y step []).mp ⟨[],x,rfl,rfl,ok⟩

theorem owner (t : Clock W) (h : Installed.Host) :
    Recovers P g loans (fun m => m.time = t ∧ m.host = h) := by
  intro x y step ok
  obtain ⟨clock,ledger⟩ := unchanged step
  exact ⟨[],y,rfl,rfl,clock.symm.trans ok.1,ledger.symm.trans ok.2⟩

theorem stopped (z : Node V W) (stable : advance P g loans z .silent = none) :
    Recovers P g loans (· = z) := by
  rintro _ y step rfl
  rw [stable] at step
  contradiction

end Koto.Kernel.Internal
