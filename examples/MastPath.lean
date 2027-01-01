import MastLimit

/-! Reject a live replacement by pointing at one interface, regardless
of its depth. All other interfaces and the proposed decoder are absent
from the counterexample. -/
namespace Koto.MastPath
open MastTree MastCut MastFront MastExec MastCover

variable {X E Y O U D : Type} {t : Tree X Y U D} {u : X → U}

def Count (D : Type) (d : Nat) :=
  (∃ h : D → Fin d, Function.Injective h) ∧ (∃ h : Fin d → D, Function.Injective h)

def Sized : {A B C F : Type} → Tree A B C F → Prop
  | _,_,_,_,.tip _ _ _ F => ∃ d, Count F d
  | _,_,_,_,.fork _ F l r => (∃ d, Count F d) ∧ Sized l ∧ Sized r

def Local (f : Task X E Y O) (a : X → U) (F : Type) :=
  (∃ x y e, a x = a y ∧ f.away x e ≠ f.away y e) ∨
  (∃ d b, Count F d ∧ Shortage f a d b)

theorem sizes (f : Task X E Y O) (a : X → U) (n) (d : Count D n) :
    Capacity f a D ↔ Capacity f a (Fin n) := by
  obtain ⟨⟨i,hi⟩,⟨j,hj⟩⟩ := d
  constructor
  · intro h b
    obtain ⟨k,hk⟩ := h b
    exact ⟨i ∘ k,fun _ _ eq => hk (hi eq)⟩
  intro h b
  obtain ⟨k,hk⟩ := h b
  exact ⟨j ∘ k,fun _ _ eq => hk (hj eq)⟩

theorem localTest (f : Task X E Y O) (a : X → U) (d : ∃ n, Count D n) :
    Fits f a D ↔ ¬ Local f a D := by
  constructor
  · rintro ⟨h,c⟩ (⟨x,y,e,eq,ne⟩|⟨n,b,num,bad⟩)
    · exact ne (congrFun (h x y eq) e)
    exact excludes _ _ _ b bad ((sizes f a n num).mp c)
  intro none
  obtain ⟨n,num⟩ := d
  refine ⟨fun x y eq => funext fun e =>
    Classical.byContradiction fun ne => none (.inl ⟨x,y,e,eq,ne⟩),
    (sizes _ _ n num).mpr ((bounded _ _ n).mpr ?_)⟩
  exact fun b bad => none (.inr ⟨n,b,num,bad⟩)

def Fault : {A B C F : Type} → {tree : Tree A B C F} → {a : A → C} →
    Front tree a → {G H : Type} → Task A G B H → Prop
  | _,_,_,F,_,_,.tip send,_,_,f => Local f send F
  | _,_,_,_,_,_,@Front.fork _ _ _ _ _ _ _ _ _ F _ _ a b l r m,_,_,f =>
    Local f (up a b m) F ∨ Fault l (left f (up a b m)) ∨ Fault r (right f (up a b m))

theorem path (v : Front t u) (f : Task X E Y O) (counts : Sized t) :
    Check v f ↔ ¬ Fault v f := by
  constructor
  · intro h
    induction h with
    | tip ok => exact (localTest _ _ counts).mp ok
    | fork ok _ _ il ir =>
      obtain ⟨top,lc,rc⟩ := counts
      rw [Fault,not_or,not_or]
      exact ⟨(localTest _ _ top).mp ok,il lc,ir rc⟩
  induction v generalizing E O with
  | tip a =>
    rw [Fault,← localTest _ _ counts]
    exact .tip
  | @fork A B C F I J K H P Q l r a b vl vr m il ir =>
    obtain ⟨top,lc,rc⟩ := counts
    rw [Fault,not_or,not_or,← localTest _ _ top]
    exact fun ⟨p,q,s⟩ => .fork p (il _ lc q) (ir _ rc s)

theorem replace (v : Front t u) (f : Task X E Y O) (counts : Sized t)
    (x₀ : X) (e₀ : E) :
    Hot v f ↔ ¬ Fault v f := (retarget v f x₀ e₀).trans (path v f counts)

end Koto.MastPath
