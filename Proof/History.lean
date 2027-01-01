import Proof.Observation

/-! Necessary conditions for deterministic compilation. Cuts include
    arbitrary trailing reductions, so a silent resolution of a choice
    cannot be hidden by taking a union of the possible visible traces. -/
namespace Koto.Observation

variable {X Y E : Type}

inductive Cut (S : Machine X E) (start : X) : List E → X → Prop where
  | start : Cut S start [] start
  | silent : Cut S start es x → S.silent x u → Cut S start es u
  | event : Cut S start es x → S.act x e u → Cut S start (es ++ [e]) u

abbrev Language (E : Type) := List E → Prop

def future (S : Machine X E) (x : X) (es : List E) : Language E :=
  fun tail => ∃ u, Cut S x (es ++ tail) u

def Deterministic (T : Action Y E) := ∀ ⦃y e u v⦄, T y e u → T y e v → u = v

structure Local (S : Machine X E) (x : X) (k : Nat) : Prop where
  bound : ∀ {es u i v}, Cut S x es u → Delay S u i v → i ≤ k
  uniform : ∀ {es u v e}, Cut S x es u → Cut S x es v →
    (∃ t, Weak S u e t) → ∃ t, Weak S v e t

def Covers (S : Machine X E) (x : X) (Y : Type) :=
  ∃ decode : Y → Language E, ∀ {es u}, Cut S x es u → ∃ y, decode y = future S x es

def Realizable (S : Machine X E) (x : X) (Y : Type) (k : Nat) :=
  ∃ (T : Action Y E) (y : Y) (R : X → Y → Nat → Prop) (n : Nat), Deterministic T ∧ Ranked S T R k ∧ R x y n

variable {S : Machine X E} {T : Action Y E} {R : X → Y → Nat → Prop}
  {x u v : X} {y y' z : Y} {k n : Nat} {es tail : List E} {e : E}

theorem Path.append (p : Path T y es y') (q : Path T y' tail z) :
    Path T y (es ++ tail) z := by
  induction p with
  | nil => exact q
  | cons step _ ih => exact .cons step (ih q)

theorem Path.unique (det : Deterministic T) (p : Path T y es y') (q : Path T y es z) :
    y' = z := by
  induction p with
  | nil => cases q; rfl
  | cons move _ ih =>
    cases q with
    | cons step tail =>
      cases det move step
      exact ih tail

theorem Path.cancel (det : Deterministic T) (p : Path T y es y')
    (q : Path T y (es ++ tail) z) : Path T y' tail z := by
  induction p with
  | nil => exact q
  | cons move _ ih =>
    cases q with
    | cons step rest =>
      cases det move step
      exact ih rest

theorem Cut.last (cut : Cut S x (es ++ [e]) u) :
    ∃ v t, Cut S x es v ∧ S.act v e t := by
  generalize eq : es ++ [e] = xs at cut
  induction cut with
  | start => simp at eq
  | silent _ _ ih => exact ih eq
  | event prev act =>
    simp at eq
    obtain ⟨rfl,rfl⟩ := eq
    exact ⟨_,_,prev,act⟩

theorem Cut.weak (cut : Cut S x es u) (step : Weak S u e v) :
    Cut S x (es ++ [e]) v := by
  induction step with
  | act step => exact .event cut step
  | silent step _ ih => exact ih (.silent cut step)

theorem Cut.extend (cut : Cut S x es u) (path : Path (Weak S) u tail v) :
    Cut S x (es ++ tail) v := by
  induction path generalizing es with
  | nil => simpa using cut
  | cons move _ ih => simpa using ih (cut.weak move)

namespace Ranked
variable (h : Ranked S T R k)
include h

theorem cut (rel : R x y n) (path : Cut S x es u) :
    ∃ z m, Path T y es z ∧ R u z m := by
  induction path with
  | start => exact ⟨_,_,.nil,rel⟩
  | silent _ step ih =>
    obtain ⟨_,_,target,next⟩ := ih
    obtain ⟨_,_,last⟩ := h.decrease next step
    exact ⟨_,_,target,last⟩
  | event _ step ih =>
    obtain ⟨_,_,target,next⟩ := ih
    obtain ⟨_,_,move,last⟩ := h.forward next step
    exact ⟨_,_,target.append (.cons move .nil),last⟩

theorem local_tests (det : Deterministic T) (rel : R x y n) : Local S x k where
  bound := by
    intro _ _ _ _ path delay
    obtain ⟨_,_,_,atCut⟩ := h.cut rel path
    exact h.bounded atCut delay
  uniform := by
    intro _ _ _ _ first second offer
    obtain ⟨_,_,left,a⟩ := h.cut rel first
    obtain ⟨_,_,right,b⟩ := h.cut rel second
    cases Path.unique (T := T) det left right
    exact (h.ready b).mpr ((h.ready a).mp offer)

/-- Every deterministic implementation factors the reachable suffix
    languages through its states. No bound on the alphabet is required. -/
theorem factors (det : Deterministic T) (rel : R x y n) (path : Path T y es z) :
    (fun tail => ∃ v, Path T z tail v) = future S x es := by
  funext tail
  apply propext
  constructor
  · rintro ⟨_,rest⟩
    obtain ⟨_,_,run,_⟩ := h.lift_path rel (path.append rest)
    exact ⟨_,Cut.start.extend run⟩
  · rintro ⟨_,run⟩
    obtain ⟨_,_,all,_⟩ := h.cut rel run
    exact ⟨_,path.cancel det all⟩

theorem covers (det : Deterministic T) (rel : R x y n) : Covers S x Y := by
  refine ⟨fun z tail => ∃ v, Path T z tail v,?_⟩
  intro es u reached
  obtain ⟨z,_,path,_⟩ := h.cut rel reached
  exact ⟨z,h.factors det rel path⟩

end Ranked
end Koto.Observation
