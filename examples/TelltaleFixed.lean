import TelltaleSchedule

namespace Koto.Telltale
variable {S W : Type}

def always (g : Net S W) : Phase S W := ⟨g,fun _ => True,fun _ _ _ => True⟩

def tick (g : Net S W) (K : State S W) := advance (always g) K

def Stable (g : Net S W) (R : State S W) :=
  ∀ e, g e → ∀ x y, R e.dst x y → packet R e x y

def core (g : Net S W) (K : State S W) : State S W :=
  fun i x y => ∃ R, refines R K ∧ Stable g R ∧ R i x y

def iterate (g : Net S W) (K : State S W) : Nat → State S W
  | 0 => K
  | n+1 => tick g (iterate g K n)

variable {g h : Net S W} {K L R : State S W}

theorem descends : refines (tick g K) K := fun _ _ _ p => p.2.1 trivial

theorem stationary : Stable g R ↔ tick g R = R := by
  constructor
  · intro s
    apply antisymm descends
    intro i x y p
    exact ⟨trivial,fun _ => p,fun e l k => s e l _ _ (k.symm ▸ p)⟩
  intro e a k x y p
  have u : tick g R a.dst x y := e.symm ▸ p
  exact u.2.2 a k rfl

theorem lower (r : refines R K) (s : Stable g R) : refines R (core g K) :=
  fun _ _ _ p => ⟨R,r,s,p⟩

theorem inside : refines (core g K) K := by
  rintro i x y ⟨_,h,_,p⟩
  exact h i x y p

theorem closed : Stable g (core g K) := by
  rintro e l x y ⟨R,h,s,p⟩
  exact (s e l x y p).mono (lower h s e.src)

theorem strengthen (h : refines K L) : refines (core g K) (core g L) :=
  lower (compose inside h) closed

theorem preserve (r : refines R K) (s : Stable g R) (n : Nat) :
    refines R (iterate g K n) := by
  induction n with
  | zero => exact r
  | succ n ih =>
    have h := monotone (always g) ih
    change refines (tick g R) _ at h
    rwa [stationary.mp s] at h

theorem fewer (n : Nat) : refines (iterate g K n) K := by
  induction n with
  | zero => exact refl _
  | succ n ih => exact compose descends ih

theorem reaches {n : Nat} (s : Stable g (iterate g K n)) :
    iterate g K n = core g K :=
  antisymm (lower (fewer _) s) (preserve inside closed _)

/-- Stable equalities survive any sequence of permitted subnetworks,
even if each step has an entirely different user-supplied encoder. -/
def allowed (g : Net S W) (a : Slot S W) :=
  ∃ h : Net S W, (∀ e, h e → g e) ∧ a.phase = always h

theorem unavoidable {xs : List (Slot S W)} (u : Play K xs L)
    (v : ∀ a ∈ xs, allowed g a) (r : refines R K) (s : Stable g R) : refines R L := by
  induction u with
  | done => exact r
  | @send K L a as T m legal _ _ ih =>
    obtain ⟨h,b,e⟩ := v a List.mem_cons_self
    apply ih (fun x p => v x (List.mem_cons_of_mem a p))
    apply compose _ (finest legal)
    rw [e]
    have z : Stable h R := fun f l => s f (b f l)
    have w := monotone (always h) r
    change refines (tick h R) _ at w
    rwa [stationary.mp z] at w

def wave (g : Net S W) : Slot S W := ⟨always g,fun _ _ _ => True⟩

theorem realize (g : Net S W) (K : State S W) (n : Nat) :
    Play K (List.replicate n (wave g)) (iterate g K n) := by
  induction n with
  | zero => exact .done _
  | succ n ih =>
    have append {A B C : State S W} {xs : List (Slot S W)} {a : Slot S W}
        (p : Play A xs B) (q : Play B [a] C) : Play A (xs ++ [a]) C := by
      induction p with
      | done => exact q
      | send l h _ k => exact .send l h (k q)
    rw [List.replicate_succ']
    apply append ih
    exact .send (usable _ _) (fun _ _ _ _ => trivial) (by rw [exactStep]; exact .done _)

end Koto.Telltale
