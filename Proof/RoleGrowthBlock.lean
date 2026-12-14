import Proof.RoleGrowthPhase

/-! A straight-line block installed at a reply boundary. One table stays
    fixed across all repetitions. Every finite prefix remains observable. -/
namespace Koto.RecursiveFunctions.Usage.Roles.Growth.Resume
open Koto.OpenHandler.Discard Koto.OpenHandler.Discard.Recursive

private theorem shorter {u v w : List α} (a : reads u v) (b : reads u w)
    (le : v.length ≤ w.length) : v <+: w := by
  obtain ⟨j,h⟩ := a
  obtain ⟨k,g⟩ := b
  have l := h.trans (List.prefix_append _ (copies u k))
  have r := g.trans (List.prefix_append _ (copies u j))
  rw [← copies_add] at l
  rw [← copies_add,Nat.add_comm] at r
  rcases List.prefix_or_prefix_of_prefix l r with p|p
  · exact p
  · rw [p.eq_of_length_le le]; exact List.prefix_rfl

private theorem silent {w : List α} : reads [] w ↔ w = [] := by
  constructor
  · rintro ⟨k,t⟩
    have z : copies ([] : List α) k = [] := by induction k <;> simp_all [copies]
    simpa [z] using t
  · rintro rfl
    exact whole _

/-- Repeat a nonempty word exactly when it follows the source and
    finishes in the same phase. -/
private theorem repeat_iff {u w : List α} (active : u ≠ []) :
    (∀ x, reads u x ↔ reads w x) ↔
    0 < w.length ∧ reads u w ∧ shift u w.length = u := by
  constructor
  · intro same
    have hit := (same w).mpr (whole w)
    refine ⟨?_,hit,?_⟩
    · apply List.length_pos_iff.mpr
      intro empty
      have eq := (same u).mp (whole u)
      rw [empty,silent] at eq
      exact active eq
    · symm
      apply identifies _ (by rw [shift_length])
      rw [← reads_after _ hit,same,reads_after _ (whole w),lap,← same]
      exact whole _
  · rintro ⟨pos,hit,loop⟩ x
    have ok (i : Nat) : reads u (copies w i) := by
      induction i with
      | zero => exact ⟨0,List.prefix_rfl⟩
      | succ i ih => rwa [copies_front,reads_after _ hit,loop]
    constructor
    · intro h
      exact ⟨x.length,shorter h (ok x.length) (by
        rw [copies_length]; exact Nat.le_mul_of_pos_right _ pos)⟩
    · rintro ⟨i,h⟩
      obtain ⟨j,g⟩ := ok i
      exact ⟨j,h.trans g⟩

/-- Compute a finite prefix without materializing the growing closure. -/
def take (u : List α) (m : Nat) :=
  ((List.replicate (m / u.length + 1) u).flatten).take m

private theorem flatten (u : List α) (k : Nat) :
    (List.replicate k u).flatten = copies u k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ,List.flatten_cons,ih,copies_front]

theorem take_reads (u : List α) (m : Nat) : reads u (take u m) := by
  unfold take
  rw [flatten]
  exact ⟨_,List.take_prefix ..⟩

theorem take_length {u : List α} (active : u ≠ []) (m : Nat) :
    (take u m).length = m := by
  unfold take
  rw [flatten,List.length_take,copies_length,Nat.succ_mul,Nat.mul_comm]
  apply Nat.min_eq_left
  have := Nat.mod_add_div m u.length
  have := Nat.mod_lt m (List.length_pos_iff.mpr active)
  omega

variable [DecidableEq α]

theorem exact_block (u : List α) (t : Nat) (w : List α) :
    (∀ x, reads (shift u t) x ↔ reads w x) ↔
      (if u = [] then w.length = 0 else 0 < w.length ∧ width u ∣ w.length) ∧
      w = take (shift u t) w.length := by
  split
  next empty =>
    have z := List.length_eq_zero_iff.mp ((shift_length u t).trans (by simp [empty]))
    rw [z,List.length_eq_zero_iff]
    exact ⟨fun h => by have := silent.mp ((h w).mpr (whole _)); simp [this,take],
      fun ⟨e,_⟩ _ => by rw [e]⟩
  next ne =>
    have active : shift u t ≠ [] := by simpa [← List.length_pos_iff,shift_length] using ne
    rw [repeat_iff active,← shift_add,shift_iff]
    have len := take_length active w.length
    constructor
    · rintro ⟨pos,hit,eq⟩
      exact ⟨⟨pos,by simpa using Phase.dvd_sub eq⟩,
        (shorter hit (take_reads _ _) (by omega)).eq_of_length_le (by omega)⟩
    · rintro ⟨⟨pos,div⟩,eq⟩
      exact ⟨pos,eq.symm ▸ take_reads _ _,by rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd div,
        Nat.add_zero,Nat.mod_mod]⟩

/-- Even a single installation from the start is impossible for a
    noncommuting plan. A finite block would give a finite report. -/
theorem possible (g : Growth (Fin n)) (name : Fin n → α) :
    (∃ w, ∀ x, (g.map name).covers x ↔ reads w x) ↔ (g.map name).commutes := by
  constructor
  · rintro ⟨w,eq⟩
    let cycle : Cycle α := ⟨[],w,0,0⟩
    have word (i : Nat) : cycle.word i = copies w i := by
      induction i with
      | zero => rfl
      | succ i ih => rw [Cycle.word,ih,copies]
    apply (g.finite_iff name (fun _ => ())).mp
    apply finite_of_graph cycle.graph
    suffices cycle.graph.source.cut = (Cycle.requests g.program name).cut from
      congrArg (OpenHandler.Discard.Recursive.Source.mk True) this
    funext x b
    apply propext
    rw [Cycle.graph_exact,g.cuts,eq]
    simp only [Cycle.covers,word,reads]
  · exact fun h => ⟨_,period_exact _ h⟩

/-- A host sends a phase. No absolute reply count enters the block. -/
theorem at_cut (g : Growth (Fin n)) (name : Fin n → α) (h : (g.map name).commutes)
    (p : Residual n g.program) (x : List α) (b : Boundary) :
    (Cycle.requests p.remaining name).cut x b ↔ b = .pending ∧
      reads (shift (g.map name).period (p.word.length % (g.map name).modulus)) x := by
  rw [g.future name h, (shift_iff (g.map name).period (p.word.length % (g.map name).modulus)
    p.word.length).mpr (by simp [modulus,h])]

end Koto.RecursiveFunctions.Usage.Roles.Growth.Resume
