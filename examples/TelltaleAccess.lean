import TelltalePruning
import TelltaleFinite

namespace Koto.Telltale

variable {V S W : Type}

def Falls (child : Rel V) (x : V) := Acc (fun y z => child z y) x

theorem escapes {child : Rel V} {x : V} (h : ¬ Falls child x) :
    ∃ y, child x y ∧ ¬ Falls child y := by
  apply Classical.byContradiction
  intro e
  exact h (.intro x fun y k => Classical.byContradiction fun r => e ⟨y,k,r⟩)

/-- A precise embedding of accessibility. The greatest stable relation
retains exactly the non-well-founded nodes on their own sides. -/
theorem lock (child : Rel V) :
    core (game child) (start V) = pairs (fun i => ¬ Falls child i.1) := by
  let K := core (game child) (start V)
  let p := fun i : Node V => ∃ s b c, b ≠ c ∧ K s ⟨s,i,b⟩ ⟨s,i,c⟩
  have sub : refines K (pairs p) := by
    rintro s ⟨u,i,b⟩ ⟨v,j,c⟩ h
    have k : start V s ⟨u,i,b⟩ ⟨v,j,c⟩ := inside _ _ _ h
    simp only [start,pairs] at k
    obtain ⟨rfl,rfl,k⟩ := k
    by_cases e : b = c
    · exact ⟨rfl,rfl,.inl e⟩
    obtain ⟨rfl,_⟩ := k.resolve_left e
    exact ⟨rfl,rfl,.inr ⟨rfl,_,b,c,e,h⟩⟩
  have step : ∀ i, p i → ∃ j, parent child j = some i ∧ p j := by
    rintro i ⟨s,b,c,e,h⟩
    have k := (closed (g:=game child) (K:=start V) (contact (parent child) s)
      ⟨s,rfl⟩ _ _ h).mono (sub (!s))
    exact ((cross _ _ _ _ _ _).mp k).resolve_left e
  have gone (x : V) (a : Falls child x) : ∀ xs, ¬p (x,xs) := by
    induction a with
    | intro x _ ih =>
      intro xs h
      obtain ⟨⟨y,l⟩,e,k⟩ := step _ h
      have r := (children child (fun y => ∃ l, p (y,l)) (x,xs)).mp ⟨(y,l),e,l,k⟩
      obtain ⟨y,d,l,m⟩ := r
      exact ih y d l m
  apply antisymm
  · refine compose sub ?_
    rintro s x y ⟨e,h,k⟩
    exact ⟨e,h,k.imp_right fun r => ⟨r.1,fun a => gone _ a _ r.2⟩⟩
  refine lower ?_ ?_
  · rintro s x y ⟨e,h,k⟩
    exact ⟨e,h,k.imp_right fun r => ⟨r.1,trivial⟩⟩
  apply stationary.mpr
  rw [game,tickPair]
  congr 1
  funext i
  exact propext ⟨And.left,fun a => ⟨a,(children _ _ _).mpr (escapes a)⟩⟩

noncomputable def answer (v : V) (s : Bool) (w : Arena V) : Bool := by
  classical
  exact decide (s = true ∧ w = root v true)

noncomputable def demand (v : V) : State Bool (Arena V) :=
  fun s => kernel (answer v s)

theorem test (p : V → Prop) (v : V) :
    refines (pairs (fun i : Node V => p i.1)) (demand v) ↔ ¬ p v := by
  classical
  constructor
  · intro h k
    have e := h true (root v false) (root v true) ⟨rfl,rfl,.inr ⟨rfl,k⟩⟩
    simp [demand,kernel,answer,root] at e
  rintro no s ⟨a,i,b⟩ ⟨u,j,c⟩ h
  simp only [pairs] at h
  rcases h with ⟨rfl,rfl,rfl|⟨rfl,z⟩⟩
  · rfl
  have e : i ≠ (v,[]) := by rintro rfl; exact no z
  simp [demand,kernel,answer,root,e]

theorem wellFounded (child : Rel V) (v : V) :
    refines (core (game child) (start V)) (demand v) ↔ Falls child v := by
  rw [lock,test (fun x => ¬ Falls child x),Classical.not_not]

end Koto.Telltale
