import Proof.ImportLayout
import Proof.RoleGrowthResumeTarget

/-! A decoded call sequence can realize every rotation of a role word
    exactly when its length and each reuse distance admit that period. -/
namespace Koto.RecursiveFunctions.Usage.Roles.Growth.Resume
open Koto.UtilityBinding

def roles (p : Growth String) := p.period.take p.modulus

def install (p : Growth String) (t : Nat) (l : Layout) : Table :=
  l.first.map fun pos => pos.bind fun i => (roles p)[(t+i) % p.modulus]?

theorem labels_at (p : Growth String) (comm : p.commutes) (ok : LengthOK p m)
    (t i : Nat) (hi : i < m) :
    (labels p t m)[i]? = (roles p)[(t+i) % p.modulus]? := by
  have ne : p.period ≠ [] := by
    intro e
    simp [LengthOK,e] at ok
    omega
  have pos : 0 < p.modulus := by simpa [modulus,comm] using (width_spec p.period).1
  have dvd : p.modulus ∣ p.period.length := by
    apply Nat.dvd_of_mod_eq_zero
    rw [modulus,ite_eq_left comm,← Nat.zero_mod (width p.period),← shift_iff,lap,shift]
  have lt := Nat.mod_lt (t+i) pos
  have small := Nat.lt_of_lt_of_le lt (Nat.le_of_dvd (List.length_pos_iff.mpr ne) dvd)
  have eq : shift p.period ((t+i) % p.modulus) = shift p.period (t+i) :=
    (shift_iff ..).mpr (by simp [modulus,comm])
  rw [reads_at (w := labels p t m) (take_reads ..) i (by rwa [labels_length ok]),← shift_add,
    roles,List.getElem?_take,ite_eq_left lt,reads_at (whole _) _ small,eq]

variable {js : List Nat}

theorem table_serves (bounds : ∀ a ∈ js, a < n) (p : Growth String) (comm : p.commutes)
    (ok : LengthOK p js.length) (same : Layout.Aligned js p.modulus) (t : Nat) :
    Serves p t js (install p t (Layout.scan n js)) := by
  apply (serves_iff _ comm ..).mpr
  refine ⟨ok,?_⟩
  apply List.ext_getElem
  · simp [labels_length ok]
  intro i hi hr
  have lt : i < js.length := by simpa using hi
  have right : i < (labels p t js.length).length := by rwa [labels_length ok]
  have h := Layout.correct bounds
  have here : js[i]? = some js[i] := List.getElem?_eq_getElem lt
  obtain ⟨j,hj⟩ := h.covers _ _ here
  have eq := same i j js[i] here (h.sound _ _ hj)
  have rank : (t+i) % p.modulus = (t+j) % p.modulus := by
    rw [Nat.add_mod,eq,← Nat.add_mod]
  have label := labels_at p comm ok t i lt
  rw [rank,List.getElem?_eq_getElem right] at label
  simp only [List.getElem_map,install,Array.getElem?_map,Option.join_eq_some_iff.mp hj,
    Option.map_some,Option.bind_some,← label]

/-- The full source history cannot repair an alias that fails this test.
    A successful installation needs only the phase and one offset per import. -/
theorem reusable_iff (bounds : ∀ a ∈ js, a < n) (p : Growth String) :
    p.commutes ∧ Supports p n js ↔
      (p.period = [] ↔ js.length = 0) ∧ p.modulus ∣ (Layout.scan n js).divisor := by
  rw [Layout.divides bounds]
  constructor
  · rintro ⟨comm,all⟩
    have ok := ((serves_iff _ comm ..).mp (all 0).choose_spec.2).1
    refine ⟨?_,?_,?_⟩
    · unfold LengthOK at ok
      split at ok <;> simp_all only [Nat.ne_of_gt]
    · unfold LengthOK at ok
      split at ok
      · exact ok.symm ▸ Nat.dvd_zero _
      · exact ok.2
    · intro i j a left right
      obtain ⟨hi,ei⟩ := List.getElem?_eq_some_iff.mp left
      obtain ⟨hj,ej⟩ := List.getElem?_eq_some_iff.mp right
      exact separates _ comm all hi hj (ei.trans ej.symm)
  · rintro ⟨empty,dvd,aligned⟩
    have comm : p.commutes := by
      by_cases h : p.commutes
      · exact h
      · simp [modulus,h] at dvd
        have zero := empty.mpr (by simp [dvd])
        simp [period] at zero
        simp [commutes,zero]
    have ok : LengthOK p js.length := by
      unfold LengthOK
      split
      · exact empty.mp (by assumption)
      · exact ⟨Nat.pos_of_ne_zero (mt empty.mpr (by assumption)),dvd⟩
    exact ⟨comm,fun t => ⟨_,by simp [install,(Layout.correct bounds).size],
      table_serves bounds p comm ok aligned t⟩⟩

/-- All used imports are forced. Unused imports stay unconstrained. -/
theorem installation_iff (bounds : ∀ a ∈ js, a < n) (p : Growth String) (comm : p.commutes)
    (all : Supports p n js) (t : Nat) (table : Table) :
    table.size = n ∧ Serves p t js table ↔ Extends (install p t (Layout.scan n js)) table := by
  have h := Layout.correct bounds
  have ok := ((serves_iff _ comm ..).mp (all t).choose_spec.2).1
  have same := ((Layout.divides bounds _).mp ((reusable_iff bounds p).mp ⟨comm,all⟩).2).2
  have base := ((serves_iff _ comm ..).mp (table_serves bounds _ comm ok same t)).2
  have len : (install p t (Layout.scan n js)).size = n := by simp [install,h.size]
  rw [serves_iff p comm]
  constructor
  · rintro ⟨size,_,fits⟩
    refine ⟨len.trans size.symm,?_⟩
    intro a name slot
    have somePos : ∃ i, (Layout.scan n js).first[a]?.join = some i := by
      cases e : (Layout.scan n js).first[a]? with
      | none => simp [install,e] at slot
      | some pos =>
        cases pos with
        | none => simp [install,e] at slot
        | some i => exact ⟨i,rfl⟩
    obtain ⟨i,hi⟩ := somePos
    have eq := (position fits i).trans (position base i).symm
    simpa [h.sound a i hi,slot] using eq
  · rintro ⟨size,more⟩
    refine ⟨size.symm.trans len,ok,?_⟩
    apply List.ext_getElem
    · simp [labels_length ok]
    intro i hi hr
    simp only [List.getElem_map]
    have lt : i < js.length := by simpa using hi
    have right : i < (labels p t js.length).length := by rwa [labels_length ok]
    apply more
    simpa [lt,right] using position base i

end Koto.RecursiveFunctions.Usage.Roles.Growth.Resume
