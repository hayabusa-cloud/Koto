import SoundingCut

namespace Koto.Sounding

variable {X Q R : Type} {g : Game X Q R} {B : X → Prop} {n m : Nat}

/-- Code is inductive even if its branching type is infinite. -/
def Settles (g : Game X Q R) (B : X → Prop) :=
  ∃ p, ∀ x, B x → Safe g p x

def Trap (g : Game X Q R) (T : (X → Prop) → Prop) :=
  ∀ B, T B → ¬ Uniform g B ∧ ∀ q, ∃ r, T (after g B q r)

theorem progress {p : Code Q R} (x : X) :
    ∃ y b k, Run g x p y b k := by
  induction p generalizing x with
  | give b => exact ⟨_,_,_,.done x b⟩
  | ask q f ih =>
    obtain ⟨r,y,e⟩ := g.total x q
    obtain ⟨z,b,k,h⟩ := ih r y
    exact ⟨z,b,k+1,.step e h⟩

theorem forever :
    ¬ Settles g B ↔ ∃ T, Trap g T ∧ T B := by
  classical
  constructor
  · intro no
    refine ⟨fun C => ¬ Settles g C,?_,no⟩
    intro C bad
    constructor
    · exact fun ⟨b,h⟩ => bad ⟨.give b,h⟩
    intro q
    apply Classical.byContradiction
    intro none
    have all : ∀ r, Settles g (after g C q r) :=
      fun r => Classical.byContradiction fun k => none ⟨r,k⟩
    exact bad ⟨.ask q (fun r => Classical.choose (all r)),
      askIff.mpr (fun r => Classical.choose_spec (all r))⟩
  rintro ⟨T,t,b⟩ ⟨p,s⟩
  induction p generalizing B with
  | give a => exact (t B b).1 ⟨a,s⟩
  | ask q k ih =>
    obtain ⟨r,e⟩ := (t B b).2 q
    exact ih r e (askIff.mp s r)

theorem Fits.mono {p : Code Q R} (h : Fits n p) (e : n ≤ m) : Fits m p := by
  induction p generalizing n m with
  | give => cases m <;> trivial
  | ask q f ih =>
    cases n with
    | zero => exact False.elim h
    | succ n =>
      cases m with
      | zero => omega
      | succ m => exact fun r => ih r (h r) (by omega)

theorem common {D : R → X → Prop} (rs : List R)
    (h : ∀ r, ∃ n, Win g n (D r)) :
    ∃ n, ∀ r ∈ rs, Win g n (D r) := by
  induction rs with
  | nil => exact ⟨0,by simp⟩
  | cons r rs ih =>
    obtain ⟨k,p,f,s⟩ := h r
    obtain ⟨l,w⟩ := ih
    refine ⟨max k l,?_⟩
    intro t a
    rcases List.mem_cons.mp a with rfl|e
    · exact ⟨p,f.mono (Nat.le_max_left _ _),s⟩
    obtain ⟨u,j,b⟩ := w _ e
    exact ⟨u,j.mono (Nat.le_max_right _ _),b⟩

/-- Local finiteness concerns the observations reachable at a
belief. Finite out-degree at each hidden state alone is weaker. -/
def Branches (g : Game X Q R) (B : X → Prop) : Prop :=
  ∃ P : (X → Prop) → Prop, P B ∧ ∀ D, P D → ∀ q,
    (∀ r, P (after g D q r)) ∧ ∃ rs : List R, ∀ r y, after g D q r y → r ∈ rs

theorem bounded (br : Branches g B) :
    Settles g B ↔ ∃ n, Win g n B := by
  constructor
  · obtain ⟨P,b,k⟩ := br
    rintro ⟨p,s⟩
    induction p generalizing B with
    | give a => exact ⟨0,.give a,True.intro,s⟩
    | ask q f ih =>
      obtain ⟨e,rs,l⟩ := k B b q
      obtain ⟨n,w⟩ := common (g:=g) (D:=after g B q) rs
        (fun r => ih r (e r) (askIff.mp s r))
      refine ⟨n+1,round.mpr (.inr ⟨q,fun r => ?_⟩)⟩
      by_cases h : r ∈ rs
      · exact w r h
      exact give ⟨false,fun y a => (h (l r y a)).elim⟩
  rintro ⟨_,p,_,s⟩
  exact ⟨p,s⟩

theorem finiteReplies (rs : List R) (full : ∀ r, r ∈ rs) :
    Branches g B :=
  ⟨fun _ => True,trivial,fun _ _ _ => ⟨fun _ => trivial,rs,fun r _ _ => full r⟩⟩

/-- Arbitrary traps coincide with finite-horizon refutations at
every depth. Different depths can have different witnesses. -/
theorem limits [Nonempty Q] (br : Branches g B) :
    (∃ T, Trap g T ∧ T B) ↔ ∀ n, ∃ w, Conflict g n w ∧ ∀ i, B (w i) := by
  simp only [← forever,bounded br,not_exists,obstruction]

end Koto.Sounding
