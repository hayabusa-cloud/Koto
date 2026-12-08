import Proof.RoleLowering

namespace Koto.RecursiveFunctions.Usage.Roles

/-- Agreement on the finite behavior of one callback includes its return
    value and the application's call cost, for each supplied token value. -/
def SameCall (f g : Term) := ∀ x, Value x → ∀ k y,
  (SourceRun k (.app f x) y ∧ Value y) ↔ (SourceRun k (.app g x) y ∧ Value y)

private theorem Calls.change {w : List (Fin n)} (calls : Calls f w x k y) (vx : Value x)
    (agree : ∀ r ∈ w, SameCall (f r) (g r)) : Calls g w x k y := by
  induction calls with
  | nil => exact .nil vx
  | @cons c x v rs rest y r first ready _ ih =>
    have call := (agree r (by simp) x vx c v).mp ⟨first,ready⟩
    exact .cons call.1 call.2 (ih ready (fun i h => agree i (by simp [h])))

/-- The original execution pays for the prefix once, then hands its actual
    token to the replacement. Hosts need agree only on roles in the derived
    suffix. Both may block on any of its intermediate inputs. -/
theorem switchHost (first : Path n e work front m) (last : Path n m extra suffix token)
    (d : Code (context n) atom) (ok : Valid scope d) (start : d.term = e)
    (vf : ∀ i, Value (f i)) (vg : ∀ i, Value (g i)) (vx : Value x)
    (agree : ∀ r ∈ suffix, SameCall (f r) (g r)) :
    (SourceRun total (e.sub (supply f x)) y ∧ Value y) ↔
      ∃ paid v rest, Calls f front x paid v ∧
        SourceRun rest (m.sub (supply g v)) y ∧ Value y ∧ total = work+paid+rest := by
  obtain ⟨next,eq,legal⟩ := first.valid d ok start
  have same {v k} (ready : Value v) :
      (SourceRun k (m.sub (supply f v)) y ∧ Value y) ↔
      (SourceRun k (m.sub (supply g v)) y ∧ Value y) := by
    rw [last.returns next legal eq vf ready,last.returns next legal eq vg ready]
    constructor <;> rintro ⟨c,calls,budget⟩
    · exact ⟨c,calls.change ready agree,budget⟩
    · exact ⟨c,calls.change ready (fun r h x vx k y => (agree r h x vx k y).symm),budget⟩
  constructor
  · rintro ⟨whole,done⟩
    obtain ⟨k,v,b,calls,tail,sum⟩ := first.factor d ok start vf vx whole done
    have changed := (same calls.value).mp ⟨tail,done⟩
    exact ⟨k,v,b,calls,changed.1,done,sum⟩
  · rintro ⟨k,v,b,calls,tail,done,rfl⟩
    have original := (same calls.value).mpr ⟨tail,done⟩
    exact ⟨(first.replay d ok start vf vx calls).append original.1,done⟩

end Koto.RecursiveFunctions.Usage.Roles
