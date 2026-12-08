import Proof.Core

/-! Linear custody through suspension and acknowledged handoff. Occurrences
    are explicit, so a malformed configuration can contain duplicate owners. -/
namespace Koto.Ownership

open Sequence (Resource)

inductive Place where
  | active (role : Nat)
  | suspended (role frame : Nat)
  | transit (sender recipient receipt : Nat)
  deriving DecidableEq, Repr

structure Claim where
  token : Resource
  place : Place
  deriving DecidableEq, Repr

abbrev Config := List Claim

def keys (s : Config) := s.map Claim.token
def Unique (s : Config) := (keys s).Nodup

inductive Move : Place → Place → Prop where
  | suspend : Move (.active r) (.suspended r f)
  | resume : Move (.suspended r f) (.active r)
  | offer (distinct : a ≠ b) : Move (.active a) (.transit a b k)
  | accept : Move (.transit a b k) (.active b)

/-- Prefix and suffix are the untouched occurrences. A retry leaves the
    escrowed token in its current place; acceptance consumes that occurrence. -/
inductive Step : Config → Config → Prop where
  | wait : Step s s
  | move (allowed : Move src dst) :
      Step (l ++ ⟨t, src⟩ :: r) (l ++ ⟨t, dst⟩ :: r)
  | acquire (fresh : t ∉ keys s) : Step s (⟨t, .active who⟩ :: s)
  | release : Step (l ++ ⟨t, .active who⟩ :: r) (l ++ r)

theorem Step.preserves {s next : Config} (h : Step s next) (safe : Unique s) :
    Unique next := by
  cases h with
  | wait => exact safe
  | move => simpa [Unique, keys] using safe
  | acquire fresh => exact List.nodup_cons.mpr ⟨fresh, safe⟩
  | @release l r t who =>
    have sub : (keys (l ++ r)).Sublist (keys (l ++ ⟨t, .active who⟩ :: r)) := by
      simp only [keys, List.map_append, List.map_cons]
      exact (List.Sublist.cons _ (List.Sublist.refl _)).append_left _
    exact safe.sublist sub

inductive Reach : Config → Config → Prop where
  | nil : Reach s s
  | step : Reach start s → Step s next → Reach start next

theorem Reach.unique {start s : Config} (h : Reach start s) (initial : Unique start) :
    Unique s := by
  induction h with
  | nil => exact initial
  | step _ transition ih => exact transition.preserves ih

/-- Counting occurrences also detects two identical claims in one frame. -/
theorem owner_count {start s : Config} (initial : Unique start) (run : Reach start s)
    (t : Resource) : (keys s).count t ≤ 1 :=
  List.nodup_iff_count.mp (run.unique initial) t

theorem duplicate_rejected (l m r : Config) (t : Resource) (a b : Place) :
    ¬ Unique (l ++ ⟨t, a⟩ :: (m ++ ⟨t, b⟩ :: r)) := by
  simp [Unique, keys, List.nodup_append]

end Koto.Ownership
