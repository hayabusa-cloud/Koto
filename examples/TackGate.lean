import TackFront

/-! Compute admissibility and minimal gates by carrying one bit per site
across a wave. The input oracle includes the common past. -/
namespace Koto.TackGate
open RippleClock RippleClock.Event RipplePorts TackSpan TackFront
variable {A : Type} (src : Nat → A → A) (allow : Event A → Bool)

def row : Nat → A → Bool
  | 0 => fun _ => true
  | r+1 =>
    let prev := row r
    let posted := fun i => prev i && allow (.post r i)
    fun i => posted i && posted (src r i) && allow (.take r i)

def ready : Event A → Bool
  | .post r i => row src allow r i
  | .take r i =>
    let posted := fun j => row src allow r j && allow (.post r j)
    posted i && posted (src r i)

def admit (e) := ready src allow e && allow e
def block (e) := ready src allow e && !allow e

theorem inputs (e : Event A) :
    ready src allow e ↔ ∀ a, Dep src a e → admit src allow a := by
  cases e with
  | post r i =>
    cases r with
    | zero => exact ⟨fun _ a h => (by cases h),fun _ => rfl⟩
    | succ r =>
      constructor
      · intro h a edge
        cases edge
        exact h
      exact fun h => h _ (.next _ _)
  | take r i =>
    change (admit src allow (.post r i) && admit src allow (.post r (src r i))) = true ↔ _
    rw [Bool.and_eq_true]
    constructor
    · rintro ⟨l,r⟩ a edge
      cases edge
      · exact l
      exact r
    exact fun h => ⟨h _ (.own _ _),h _ (.remote _ _)⟩

variable {V W R : Type} [DecidableEq A] (p q : Program A V W R) (l : Cut A)
  (oracle : ∀ e, allow e ↔ Free p q l e)

include oracle in
theorem correct (e : Event A) : admit p.src allow e ↔ Region p q l e := by
  suffices ∀ n, ∀ a, rank a < n → (admit p.src allow a ↔ Region p q l a) from
    this _ e (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => intro a bad; omega
  | succ n ih =>
    intro a bound
    rw [admit,Bool.and_eq_true,inputs,equation,oracle,and_comm]
    exact and_congr_right fun _ => forall_congr' fun b => forall_congr' fun edge =>
      ih b (Nat.lt_of_lt_of_le (strict p.src _ _ edge) (Nat.le_of_lt_succ bound))

include oracle in
theorem detects (e : Event A) : block p.src allow e ↔ Gate p q l e := by
  have go : ready p.src allow e ↔ ∀ a, Dep p.src a e → Region p q l a := by
    rw [inputs]
    exact forall_congr' fun a => forall_congr' fun _ => correct allow p q l oracle a
  rw [block,Bool.and_eq_true,Bool.not_eq_true',go,← Bool.not_eq_true,oracle,Gate,equation]
  exact ⟨fun ⟨h,g⟩ => ⟨fun a => g a.1,h⟩,fun ⟨g,h⟩ => ⟨h,fun a => g ⟨a,h⟩⟩⟩

end Koto.TackGate
