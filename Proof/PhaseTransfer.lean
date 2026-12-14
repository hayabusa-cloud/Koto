import Proof.PhaseRoutes

/-! A change may be requested at any reply boundary. Unless a source
    of fresh information is available, delay cannot restore a lost phase. -/
namespace Koto.Phase

/-- Test one observed rank at one possible cut, even after a chosen
    number of replies. Every such test gives the same divisibility law. -/
theorem delay_iff (a b t delay : Nat) :
    (∀ u, u % a = t % a → (u + delay) % b = (t + delay) % b) ↔ b ∣ a := by
  constructor
  · intro ok
    have d := dvd_sub (ok (t+a) (by simp))
    rwa [show t+a+delay-(t+delay) = a by omega] at d
  · intro div u same
    have eq : u % b = t % b := by
      simpa only [Nat.mod_mod_of_dvd _ div] using congrArg (· % b) same
    rw [← Nat.mod_add_mod u b delay,eq,Nat.mod_add_mod]

namespace Routes
variable [DecidableEq Q] (r : Routes Q) (d : Q → Nat) (b : Nat)

/-- Add the option to switch to the new entry at any old site. The
    existing least-field calculation distributes over that option. -/
theorem prepare (x : Q) :
    r.need (fun y => Nat.lcm (d y) b) x = Nat.lcm (r.need d x) b := by
  apply Nat.dvd_antisymm
  · refine (r.divides ..).mpr ?_
    intro y reach
    exact Nat.lcm_dvd (Nat.dvd_trans ((r.divides ..).mp (Nat.dvd_refl _) y reach)
      (Nat.dvd_lcm_left _ _)) (Nat.dvd_lcm_right _ _)
  · refine Nat.lcm_dvd ((r.divides ..).mpr ?_) ?_
    · intro y reach
      exact Nat.dvd_trans (Nat.dvd_lcm_left (d y) b)
        ((r.divides _ x _).mp (Nat.dvd_refl _) y reach)
    · exact Nat.dvd_trans (Nat.dvd_lcm_right (d x) b)
        (r.local_dvd (fun y => Nat.lcm (d y) b) x)

/-- A finite itinerary can include any number of replies and permitted
    moves. A refused move still yields no state. -/
theorem prepared_run (s : Q × Nat) (events : List (Event Q)) :
    let w := fun x => Nat.lcm (r.need d x) b
    r.run w (report w s) events = (r.run (fun _ => 0) s events).map (report w) := by
  have h := ((r.compatible_iff _ _).mp
    (r.compatible (fun y => Nat.lcm (d y) b))).2 s events
  have eq := funext (r.prepare d b)
  rw [eq] at h
  exact h

/-- Once a transfer becomes unavailable, old moves cannot restore it. -/
theorem inherited {x y : Q} (path : r.Reach x y) (ok : b ∣ r.need d y) :
    b ∣ r.need d x := Nat.dvd_trans ok (r.projects d path)

end Routes
end Koto.Phase
