import TelltaleFixed

namespace Koto.Telltale

/-- Infinitary observation stages. Only finite strings of steps
from now denote finite executions. A limit takes an intersection. -/
inductive Horizon (I : Type) where
  | now
  | later (a : Horizon I)
  | limit (f : I → Horizon I)

variable {S W I V : Type}

def stage (g : Net S W) (K : State S W) : Horizon I → State S W
  | .now => K
  | .later a => tick g (stage g K a)
  | .limit f => fun i x y => ∀ j, stage g K (f j) i x y

def time : Nat → Horizon I
  | 0 => .now
  | n+1 => .later (time n)

theorem atTime (g : Net S W) (K : State S W) (n : Nat) :
    stage g K (time (I:=I) n) = iterate g K n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [time,stage,iterate,ih]

theorem survives {g : Net S W} {K R : State S W} (r : refines R K) (s : Stable g R)
    (h : Horizon I) : refines R (stage g K h) := by
  induction h with
  | now => exact r
  | later t ih =>
    have a := monotone (always g) ih
    change refines (tick g R) _ at a
    rwa [stationary.mp s] at a
  | limit f ih => exact fun i x y e j => ih j i x y e

/-- Prune all leaves on a tick. A node still present at a limit
must have survived all the indicated earlier stages. -/
def live (child : Rel V) : Horizon I → V → Prop
  | .now, _ => True
  | .later a, x => live child a x ∧ ∃ y, child x y ∧ live child a y
  | .limit f, x => ∀ j, live child (f j) x

theorem parentLive {child : Rel V} {x y : V} (e : child x y) (t : Horizon I) :
    live child t y → live child t x := by
  induction t with
  | now => exact fun _ => trivial
  | later a ih => exact fun h => ⟨ih h.1,y,e,h.1⟩
  | limit f ih => exact fun h j => ih j (h j)

theorem moreChildren {child : Rel V} {x y : V} (e : ∀ z, child x z → child y z)
    (t : Horizon I) : live child t x → live child t y := by
  induction t with
  | now => exact fun _ => trivial
  | later a ih =>
    rintro ⟨l,z,k,h⟩
    exact ⟨ih l,z,e z k,h⟩
  | limit f ih => exact fun h j => ih j (h j)

namespace Horizon

/-- The graph of all notations at a fixed branching type. Limits
inherit the union of their constituents' children. -/
def branch : Rel (Horizon I)
  | .now, _ => False
  | .later a, b => a = b
  | .limit f, b => ∃ j, branch (f j) b

theorem present (t : Horizon I) : live branch t t := by
  induction t with
  | now => trivial
  | later a ih =>
    have e : branch (.later a) a := rfl
    exact ⟨parentLive e a ih,a,e,ih⟩
  | limit f ih =>
    intro j
    exact moreChildren (child:=branch) (x:=f j) (y:=.limit f)
      (fun _ h => ⟨j,h⟩) (f j) (ih j)

theorem absent (t : Horizon I) : ∀ u, branch t u → ¬ live branch t u := by
  induction t with
  | now => exact fun _ h => False.elim h
  | later a ih =>
    intro u e h
    change a = u at e
    subst u
    obtain ⟨_,v,d,l⟩ := h
    exact ih v d l
  | limit f ih =>
    rintro u ⟨j,k⟩ h
    exact ih j u k (h j)

theorem strict (t : Horizon I) : ¬ live branch (.later t) t := by
  rintro ⟨_,v,d,h⟩
  exact absent t v d h

end Horizon
end Koto.Telltale
