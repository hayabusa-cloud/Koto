import Proof.Phase
import Proof.CallbackGraphSearch

/-! Schedule information that survives any number of authorized moves.
    Zero means exact age. A move consumes no reply and needs no clock. -/
namespace Koto.Phase
open Koto.OpenHandler.Discard.Recursive (Enumeration)
open Koto.OpenHandler.Discard.Recursive.Search (table table_paths table_covers)

structure Routes (Q : Type) where
  sites : Enumeration Q
  next : Q → List Q

namespace Routes

variable [DecidableEq Q] (r : Routes Q) (localSize : Q → Nat)

-- For enumeration only, proposing a missing edge stays at the same site.
private def visit (x y : Q) := if y ∈ r.next x then y else x

inductive Reach (r : Routes Q) (x : Q) : Q → Prop where
  | here : Reach r x x
  | move : Reach r x y → z ∈ r.next y → Reach r x z

omit [DecidableEq Q] in
theorem Reach.trans {r : Routes Q} (a : Reach r x y) (b : Reach r y z) : Reach r x z := by
  induction b with
  | here => exact a
  | move _ edge ih => exact ih.move edge

def future (x : Q) := (table r.sites r.sites r.visit x).map (·.state)

theorem future_iff (x y : Q) : y ∈ r.future x ↔ Reach r x y := by
  constructor
  · intro hit
    obtain ⟨n,mem,rfl⟩ := List.mem_map.mp hit
    rw [← table_paths _ _ _ _ _ mem]
    have follows (w : List Q) (q : Q) (h : Reach r x q) : Reach r x (w.foldl r.visit q) := by
      induction w generalizing q with
      | nil => exact h
      | cons a w ih =>
        apply ih
        rw [visit]
        split
        · exact h.move (by assumption)
        · exact h
    exact follows _ _ .here
  · intro reach
    obtain ⟨w,hw⟩ : ∃ w : List Q, w.foldl r.visit x = y := by
      induction reach with
      | here => exact ⟨[],rfl⟩
      | @move q z _ edge ih =>
        obtain ⟨w,eq⟩ := ih
        exact ⟨w ++ [z],by simp [List.foldl_append,eq,visit,edge]⟩
    obtain ⟨n,hn,eq⟩ := table_covers r.sites r.sites r.visit x w
    exact List.mem_map.mpr ⟨n,hn,eq.trans hw⟩

def need (x : Q) := ((r.future x).map localSize).foldr Nat.lcm 1

theorem divides (x : Q) (a : Nat) :
    r.need localSize x ∣ a ↔ ∀ y, Reach r x y → localSize y ∣ a := by
  simp only [← future_iff,need]
  induction r.future x with
  | nil => simp
  | cons y ys ih =>
    rw [List.map_cons,List.foldr_cons,Nat.lcm_dvd_iff,ih]
    simp

theorem same (x : Q) (i j : Nat) :
    i % r.need localSize x = j % r.need localSize x ↔
    ∀ y, Reach r x y → i % localSize y = j % localSize y := by
  simp only [← future_iff,need]
  induction r.future x with
  | nil => simp [Nat.mod_one]
  | cons y ys ih =>
    rw [List.map_cons,List.foldr_cons,joint,ih]
    simp

theorem projects (path : Reach r x y) : r.need localSize y ∣ r.need localSize x := by
  apply (r.divides ..).mpr
  intro z hz
  exact (r.divides ..).mp (Nat.dvd_refl _) z (path.trans hz)

theorem local_dvd (x : Q) : localSize x ∣ r.need localSize x :=
  (r.divides ..).mp (Nat.dvd_refl _) x .here

/-- Each site can read its schedule and each edge can carry the next
    report. The canonical fields divide every solution of these local checks. -/
def Compatible (width : Q → Nat) : Prop :=
  ∀ x, localSize x ∣ width x ∧ ∀ y ∈ r.next x, width y ∣ width x

theorem compatible : r.Compatible localSize (r.need localSize) :=
  fun x => ⟨r.local_dvd _ x,fun _ edge => r.projects _ (.move .here edge)⟩

theorem least (ok : r.Compatible localSize width) (x : Q) : r.need localSize x ∣ width x := by
  apply (r.divides ..).mpr
  intro y reach
  apply Nat.dvd_trans (ok y).1
  induction reach with
  | here => exact Nat.dvd_refl _
  | move _ edge ih => exact Nat.dvd_trans ((ok _).2 _ edge) ih

inductive Event (Q : Type) where
  | reply
  | move (destination : Q)

def report (width : Q → Nat) (s : Q × Nat) := (s.1, s.2 % width s.1)

def step (width : Q → Nat) (s : Q × Nat) : Event Q → Option (Q × Nat)
  | .reply => some (s.1,(s.2+1) % width s.1)
  | .move y => if y ∈ r.next s.1 then some (y,s.2 % width y) else none

def run (width : Q → Nat) (s : Q × Nat) (events : List (Event Q)) := events.foldlM (r.step width) s

private theorem advance (ok : r.Compatible localSize width) (s : Q × Nat) (e : Event Q) :
    r.step width (report width s) e =
      (r.step (fun _ => 0) s e).map (report width) := by
  cases e with
  | reply => simp [step,report,Nat.mod_add_mod]
  | move y =>
    by_cases edge : y ∈ r.next s.1
    · simp [step,report,edge,Nat.mod_mod_of_dvd _ ((ok _).2 y edge)]
    · simp [step,report,edge]

/-- Local checks are necessary and sufficient for a field that recovers
    the current phase and preserves the outcome of every finite itinerary,
    including moves refused by the policy. -/
theorem compatible_iff (width : Q → Nat) :
    r.Compatible localSize width ↔
      (∀ s, report localSize (report width s) = report localSize s) ∧
      ∀ s events, r.run width (report width s) events =
        (r.run (fun _ => 0) s events).map (report width) := by
  constructor
  · intro ok
    refine ⟨fun s => Prod.ext rfl (Nat.mod_mod_of_dvd _ (ok _).1),?_⟩
    intro s events
    induction events generalizing s with
    | nil => rfl
    | cons e es ih =>
      rw [run,run,List.foldlM_cons,List.foldlM_cons,advance r localSize ok]
      cases r.step (fun _ => 0) s e with
      | none => rfl
      | some next => exact ih next
  · rintro ⟨view,moves⟩ x
    constructor
    · have h := congrArg Prod.snd (view (x,width x))
      apply Nat.dvd_of_mod_eq_zero
      simpa [report] using h.symm
    · intro y edge
      have h := moves (x,width x) [.move y]
      apply Nat.dvd_of_mod_eq_zero
      simpa [run,step,report,edge] using h.symm

end Routes
end Koto.Phase
