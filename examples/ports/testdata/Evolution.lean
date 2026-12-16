import Triangle

/-! Before new pairs become possible, every sender observation is already
    possible. The receiver and target use the same meanings in both rules. -/
namespace Evolution
open Koto.Port.Cut.Handoff

variable {X A : Type} (v : Views X) (old : A → X)

/-- Restrict the population. The names of the local classes are arbitrary. -/
def before : Views A :=
  ⟨v.stored ∘ old,v.known ∘ old,v.target ∘ old⟩

/-- A local record serves the old rule. Later, the sender is allowed to
    transmit any deterministic function of that record. -/
def Survives (k : Nat) (record : X → Nat) :=
  (∀ x y, v.stored x = v.stored y → record x = record y) ∧
  (before v old).Fits k (record ∘ old) ∧
  ∃ (Y : Type) (send : Nat → Y), v.Works (send ∘ record)

theorem survives_iff (covered : ∀ x, ∃ a, v.stored (old a) = v.stored x)
    (k record) : Survives v old k record ↔ v.Fits k record := by
  constructor
  · rintro ⟨locality,prior,Y,send,valid⟩
    refine ⟨?_,locality,fun x y known same => valid.2 x y known (congrArg send same)⟩
    intro x
    obtain ⟨a,ha⟩ := covered x
    rw [← locality _ _ ha]
    exact prior.1 a
  · rintro ⟨bound,ok⟩
    exact ⟨ok.1,⟨fun a => bound (old a),fun a b => ok.1 (old a) (old b),
      fun a b => ok.2 (old a) (old b)⟩,Nat,id,ok⟩

/-- On every finite instance with a solution the larger optimum is the
    precise number of symbols to retain, even with unbounded bandwidth. -/
theorem storage [DecidableEq X] {xs : List X} (all : ∀ x, x ∈ xs)
    (covered : ∀ x, ∃ a, v.stored (old a) = v.stored x)
    {k f} (found : v.solve xs = some (k,f)) (m) :
    (∃ record, Survives v old m record) ↔ k ≤ m := by
  obtain ⟨ok,best⟩ := v.minimum all found
  constructor
  · rintro ⟨g,h⟩
    exact best m g ((survives_iff v old covered m g).mp h)
  · intro le
    exact ⟨f,(survives_iff v old covered m f).mpr
      ⟨fun x => Nat.lt_of_lt_of_le (ok.1 x) le,ok.2⟩⟩

section Score
set_option maxHeartbeats 16000000
set_option maxRecDepth 16384

-- The first player initially chooses only Blue or Scout. The second
-- player's three moves are already represented in these four turns.
def previous (x : Fin 4) : Fin 6 := ⟨x.val + 2,by omega⟩

theorem covered : ∀ x, ∃ a, views.stored (previous a) = views.stored x := by
  decide +kernel

theorem previous_minimum :
    ((before views previous).solve (List.finRange 4)).map Prod.fst = some 2 := by
  decide +kernel

theorem change (m) : (∃ record, Survives views previous m record) ↔ 3 ≤ m := by
  have h := Triangle.capacity
  cases e : Transfer.solution sites with
  | none => simp [e] at h
  | some entry =>
    obtain ⟨k,f⟩ := entry
    simp [e] at h
    subst k
    exact storage views previous List.mem_finRange covered e m

theorem lost : ¬ ∃ record, Survives views previous 2 record := by
  rw [change]
  decide

#print axioms survives_iff
#print axioms storage
#print axioms covered
#print axioms previous_minimum
#print axioms change
#print axioms lost

end Score
end Evolution
