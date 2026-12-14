import Std

/-! Minimal extra information beside a retained phase. A modulus of zero
    represents an exact unbounded count, since x % 0 = x in Lean. -/
namespace Koto.Phase

/-- Number of distinguishable laps at one fixed old phase. -/
def extra (old target : Nat) : Nat :=
  if old = 0 then 1 else Nat.lcm old target / old

theorem span (a b : Nat) : a * extra a b = Nat.lcm a b := by
  unfold extra
  split
  · subst a; simp
  · exact Nat.mul_div_cancel' (Nat.dvd_lcm_left _ _)

theorem count (b : Nat) (pos : 0 < a) : extra a b = b / Nat.gcd a b := by
  rw [extra,ite_eq_right (Nat.ne_of_gt pos),Nat.lcm_eq_mul_div,
    Nat.mul_div_assoc _ (Nat.gcd_dvd_right _ _),Nat.mul_div_cancel_left _ pos]

theorem reuse_iff (a b : Nat) : extra a b = 1 ↔ b ∣ a := by
  rw [← Nat.lcm_eq_left_iff_dvd,← span]
  by_cases pos : a = 0
  · simp [pos,extra]
  constructor
  · intro eq; rw [eq,Nat.mul_one]
  · intro eq
    exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero pos) (by simpa using eq)

theorem dvd_sub {x y d : Nat} (eq : x % d = y % d) : d ∣ x - y := by
  rw [← Nat.div_add_mod x d, ← Nat.div_add_mod y d, eq, Nat.add_sub_add_right, ← Nat.mul_sub]
  exact Nat.dvd_mul_right _ _

private theorem agree {x y d : Nat} (le : y ≤ x) (h : d ∣ x-y) : x % d = y % d := by
  have e : (x-y+y) % d = y % d := by
    rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd h,Nat.zero_add,Nat.mod_mod]
  rwa [Nat.sub_add_cancel le] at e

/-- A report must distinguish two counts precisely when some retained
    view can distinguish them. Zero absorbs all finite moduli. -/
theorem joint (a b x y : Nat) :
    x % Nat.lcm a b = y % Nat.lcm a b ↔ x % a = y % a ∧ x % b = y % b := by
  constructor
  · intro h
    exact ⟨by simpa only [Nat.mod_mod_of_dvd _ (Nat.dvd_lcm_left a b)] using congrArg (· % a) h,
           by simpa only [Nat.mod_mod_of_dvd _ (Nat.dvd_lcm_right a b)] using congrArg (· % b) h⟩
  · rintro ⟨ha,hb⟩
    rcases Nat.le_total y x with le|le
    · exact agree le (Nat.lcm_dvd (dvd_sub ha) (dvd_sub hb))
    · exact (agree le (Nat.lcm_dvd (dvd_sub ha.symm) (dvd_sub hb.symm))).symm

def supplement (a b x : Nat) := x / a % extra a b

/-- Keep the phase and this many completed laps. The two fields recover
    the optimal joint report without consulting any other history. -/
theorem restore (a b x : Nat) :
    x % a + a * supplement a b x = x % Nat.lcm a b := by
  rw [← span,Nat.mod_mul,supplement]

theorem recover (a b x : Nat) :
    (x % a + a * supplement a b x) % b = x % b := by
  rw [restore,Nat.mod_mod_of_dvd _ (Nat.dvd_lcm_right _ _)]

def Sufficient (a b : Nat) (msg : Nat → M) :=
  ∀ x y, (x % a, msg x) = (y % a, msg y) → x % b = y % b

private theorem collision (f : Fin (m+1) → Fin m) : ∃ i j, i < j ∧ f i = f j := by
  apply Classical.byContradiction
  intro no
  have inj : Function.Injective f := by
    intro i j eq
    rcases Nat.lt_trichotomy i.val j.val with lt|same|gt
    · exact False.elim (no ⟨i,j,lt,eq⟩)
    · exact Fin.ext same
    · exact False.elim (no ⟨j,i,gt,eq.symm⟩)
  have nd : ((List.finRange (m+1)).map f).Nodup :=
    (List.nodup_finRange _).map (f := f) (fun _ _ ne eq => ne (inj eq))
  have h := nd.length_le_of_subset (l₂ := List.finRange m) (fun i _ => List.mem_finRange i)
  simp at h
  omega

/-- Arbitrary encoders may inspect the full count. At phase zero alone,
    two of the first m+1 laps must share any message in Fin m. -/
theorem extra_iff (a b m : Nat) :
    (∃ msg : Nat → Fin m, Sufficient a b msg) ↔ 0 < extra a b ∧ extra a b ≤ m := by
  constructor
  · rintro ⟨send,ok⟩
    by_cases zero : a = 0
    · have := (send 0).isLt
      simp [zero,extra]
      omega
    obtain ⟨i,j,lt,eq⟩ := collision (m := m) (fun k => send (a*k.val))
    have h := ok (a*j.val) (a*i.val) (by simp [eq])
    have div := dvd_sub h
    rw [← Nat.mul_sub] at div
    have multiple := Nat.lcm_dvd (Nat.dvd_mul_right a (j.val-i.val)) div
    rw [← span] at multiple
    have pos := Nat.pos_of_ne_zero zero
    have diff : 0 < j.val - i.val := Nat.sub_pos_of_lt lt
    have le := Nat.le_of_dvd (Nat.mul_pos pos diff) multiple
    have cap := Nat.le_of_mul_le_mul_left le pos
    have ne : extra a b ≠ 0 := by
      intro dead
      obtain ⟨k,hk⟩ := multiple
      simp [dead] at hk
      exact Nat.ne_of_gt (Nat.mul_pos pos diff) hk
    omega
  · rintro ⟨pos,cap⟩
    let send (x : Nat) : Fin m := ⟨supplement a b x,Nat.lt_of_lt_of_le (Nat.mod_lt _ pos) cap⟩
    refine ⟨send,?_⟩
    intro x y eq
    have lo : x % a = y % a := congrArg Prod.fst eq
    have hi : supplement a b x = supplement a b y := congrArg (fun t => t.2.val) eq
    rw [← recover a b x,← recover a b y,lo,hi]

end Koto.Phase
