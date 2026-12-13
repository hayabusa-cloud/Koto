import SplitGuard
import SplitResize

/-! The replacement was prepared at entry. The allocation is computed
for a later cut of the original room, after both tables have sent. -/
namespace Koto.LobbyPlacement
open Link Link.Buffered Link.QueuedReplacement ResizeCertificate
set_option maxRecDepth 32768
set_option maxHeartbeats 12000000

deriving instance DecidableEq for RoleBranches.Row

/-- Only table 2 has reported. -/
def observed : RoleGuard.Point initial.size := fun i => if i.val = 2 then 3 else 0

def install (next : Capacity) : Prop :=
  Fits next cut.queues ∧ RoleGuard.Preserves old next cut
    ⟨replaceRole cut.roles RoleChange.focus RoleChange.revised, cut.queues⟩

theorem joint (next : Capacity) :
    install next ↔ ∀ a b : Fin initial.size, a ≠ b →
      (reported (a,b)).2.allows (reported (a,b)).1 (next (a,b)) := by
  have seen : Lifetime.Causal.Below observed (RoleGuard.pos committed) := by
    unfold Lifetime.Causal.Below
    decide
  have path : RoleBranches.Pass observed RoleChange.program.rows RoleChange.program.entry := by
    rw [show RoleChange.program.entry = 2 by decide +kernel]
    exact .yes (j := 0) (row := ⟨⟨2,by decide⟩,3,1,0⟩) (by decide +kernel) (by decide) .accept
  have pass := (RoleBranches.pass_iff observed RoleChange.condition).mp path
  have guard := RoleChange.resizeFromGuard (w := committed) (u := cut)
    reached (by decide) seen pass next
  exact guard.trans ((capacity_iff (next := next) cut
    (run_fits reached (fun _ => Nat.zero_le _))).symm.trans (everyResize next))

def allocation : Capacity := fun r => (reported r).2.minimum

def routes : List Route := reference.filterMap fun
  | .send i j _ => some (i,j)
  | _ => none

def slots (c : Capacity) := (routes.map c).sum

theorem minimal :
    routes.Nodup ∧ routes.length = 28 ∧ slots old = 112 ∧ slots allocation = 16 ∧
    install allocation ∧ ∀ next, install next → slots allocation ≤ slots next := by
  refine ⟨by decide, by decide, by decide, by decide, (joint _).mpr ?_, ?_⟩
  · unfold Resize.Bound.allows
    decide
  · intro next ok
    have domain : ∀ r ∈ routes, r.1 < initial.size ∧ r.2 < initial.size ∧ r.1 ≠ r.2 := by decide
    have bound : ∀ r ∈ routes, allocation r ≤ next r := by
      rintro ⟨i,j⟩ mem
      obtain ⟨hi,hj,ne⟩ := domain _ mem
      exact ((joint next).mp ok ⟨i,hi⟩ ⟨j,hj⟩ (fun eq => ne (congrArg Fin.val eq))).1
    unfold slots
    suffices ∀ rs : List Route, (∀ r ∈ rs, allocation r ≤ next r) →
        (rs.map allocation).sum ≤ (rs.map next).sum from this _ bound
    intro rs
    induction rs with
    | nil => exact fun _ => Nat.le_refl _
    | cons r rs ih =>
      intro le
      simp only [List.map_cons,List.sum_cons]
      exact Nat.add_le_add (le r (by simp)) (ih fun a h => le a (by simp [h]))

#koto_audit joint
#koto_audit minimal
end Koto.LobbyPlacement
