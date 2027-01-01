import SoundingLimit

namespace Koto.Sounding.Delay

abbrev State := Option Nat × Bool
abbrev Reply := Sum Nat (Option Bool)

def next (x : State) (j : Nat) : Reply × State :=
  match x.1 with
  | none => (.inl j,some j,x.2)
  | some 0 => (.inr (some x.2),some 0,x.2)
  | some (d+1) => (.inr none,some d,x.2)

def clock : Game State Unit Reply where
  due := Prod.snd
  step x _ r y := ∃ d, next x d = (r,y)
  total x _ := ⟨_,_,0,rfl⟩
  keep := by
    rintro ⟨_|(_|d),b⟩ _ r y ⟨i,e⟩ <;> cases e <;> rfl

def poll : Nat → Code Unit Reply
  | 0 => .ask () fun r => match r with
    | .inr (some b) => .give b
    | _ => .give false
  | n+1 => .ask () fun r => match r with
    | .inr (some b) => .give b
    | _ => poll n

theorem sufficient {n d : Nat} (e : d ≤ n) (b : Bool) :
    Safe clock (poll n) (some d,b) := by
  induction n generalizing d with
  | zero =>
    have k : d = 0 := by omega
    subst d
    rintro r y ⟨j,h⟩
    cases h
    rfl
  | succ n ih =>
    rintro r y ⟨j,h⟩
    cases d with
    | zero => cases h; rfl
    | succ d => cases h; exact ih (by omega)

def Pair (B : State → Prop) (d : Option Nat) := ∀ b, B (d,b)

theorem needs {n : Nat} {B : State → Prop} (e : Pair B (some n)) :
    ¬ Win clock n B := by
  induction n generalizing B with
  | zero =>
    intro k
    obtain ⟨b,l⟩ := zero.mp k
    have a : (!b) = b := l _ (e (!b))
    cases b <;> contradiction
  | succ n ih =>
    intro k
    rcases round.mp k with ⟨b,l⟩|⟨q,l⟩
    · have a : (!b) = b := l _ (e (!b))
      cases b <;> contradiction
    exact ih (fun b => ⟨_,e b,0,rfl⟩) (l (.inr none))

/-- Choosing any delay and announcing it supports a well-founded
controller. No finite interrogation budget suffices. -/
theorem announced :
    let B := fun x : State => x.1 = none
    Settles clock B ∧ ∀ n, ¬ Win clock n B := by
  constructor
  · refine ⟨.ask () (fun r => Sum.elim poll (fun _ => .give false) r),?_⟩
    rintro ⟨d,b⟩ (e : d = none) r y ⟨i,h⟩
    subst d
    cases h
    exact sufficient (Nat.le_refl _) _
  intro n k
  cases n with
  | zero =>
    obtain ⟨b,l⟩ := zero.mp k
    have a : (!b) = b := l (none,!b) rfl
    cases b <;> contradiction
  | succ n =>
    rcases round.mp k with ⟨b,l⟩|⟨q,l⟩
    · have a : (!b) = b := l (none,!b) rfl
      cases b <;> contradiction
    exact needs (n:=n) (fun b => ⟨(none,b),rfl,n,rfl⟩) (l (.inl n))

/-- When the delay is hidden, a silent reply preserves the entire
uncertainty. Every finite sample nevertheless admits a controller. -/
theorem hidden :
    let B := fun x : State => x.1 ≠ none
    ¬ Settles clock B ∧
      ∀ xs : List State, (∀ x ∈ xs, B x) → Settles clock (fun x => x ∈ xs) := by
  constructor
  · apply forever.mpr
    refine ⟨fun D => ∀ n, Pair D (some n),?_,fun _ _ => by simp⟩
    intro D p
    constructor
    · rintro ⟨b,l⟩
      have a : (!b) = b := l _ (p 0 (!b))
      cases b <;> contradiction
    exact fun _ => ⟨.inr none,fun d b => ⟨_,p (d+1) b,0,rfl⟩⟩
  intro xs h
  have bound : ∃ n, ∀ x ∈ xs, ∃ d ≤ n, x.1 = some d := by
    induction xs with
    | nil => exact ⟨0,by simp⟩
    | cons x xs ih =>
      obtain ⟨n,l⟩ := ih (fun y m => h y (List.mem_cons_of_mem _ m))
      obtain ⟨d,k⟩ := Option.ne_none_iff_exists'.mp (h x List.mem_cons_self)
      refine ⟨max n d,?_⟩
      intro y t
      rcases List.mem_cons.mp t with rfl|m
      · exact ⟨d,Nat.le_max_right _ _,k⟩
      obtain ⟨j,e,r⟩ := l y m
      exact ⟨j,Nat.le_trans e (Nat.le_max_left _ _),r⟩
  obtain ⟨n,l⟩ := bound
  refine ⟨poll n,?_⟩
  rintro ⟨x,b⟩ k
  obtain ⟨d,e,r⟩ := l _ k
  change x = some d at r
  subst x
  exact sufficient e b

end Koto.Sounding.Delay
