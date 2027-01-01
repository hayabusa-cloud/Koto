import FurlPhase

/-! Lower bounds against all causal strategies, including ones with
unbounded memory, arbitrary recoding, and the entire visible history. -/
namespace Koto.FurlBound
open FurlFlow FurlHead FurlPhase

abbrev Stream (a : Nat) := Nat → Fin a
variable {a : Nat} {P B : Type} (r : Nat)
def turns (h : Stream a) (i : Nat) := decide (r ≤ (h i).val)
def Same (h t : Stream a) (i : Nat) := ∀ j, j < i → h j = t j
def put (h : Stream a) (i : Nat) (x : Fin a) : Stream a :=
  fun j => if j = i then x else h j

structure Code (a : Nat) (P B : Type) where
  out : Stream a → Nat → P × B
  wait : Stream a → Nat → P → Prop
  read : Stream a → Nat → P × B → Nat

variable (c : Code a P B)

structure Valid : Prop where
  localOut : ∀ h t i, Same h t (i+1) → c.out h i = c.out t i
  localIn : ∀ h t i, Same h t i → c.wait h i = c.wait t i ∧ c.read h i = c.read t i
  safe : ∀ h, Safe (flow (turns r h)) (fun i => (c.out h i).1) (c.wait h)
  lossless : ∀ h i, c.read h i (c.out h i) = (h i).val

theorem earlier (h : Stream a) i x : Same (put h i x) h i := by
  intro j m
  simp [put,Nat.ne_of_lt m]

theorem separate (v : Valid r c) (h i) {x y : Fin a}
    (e : c.out (put h i x) i = c.out (put h i y) i) : x = y := by
  have f := v.lossless (put h i x) i
  rw [(v.localIn _ _ i (earlier h i x)).2,e,← (v.localIn _ _ i (earlier h i y)).2,
    v.lossless] at f
  exact Fin.ext (by simpa [put] using f.symm)

def Plain (h : Stream a) := ∀ i, (h i).val < r

theorem fixed (v : Valid r c) (ps : List P) (i : Nat) (s : Stream a) (plain : Plain r s)
    (covers : ∀ t, Plain r t → Same t s i → ∀ j, i ≤ j → (c.out t j).1 ∈ ps) :
    ∃ h n p, Plain r h ∧ ∀ t, Plain r t → Same t h n → (c.out t n).1 = p := by
  classical
  by_cases uniform : ∀ t, Plain r t → Same t s i → (c.out t i).1 = (c.out s i).1
  · exact ⟨s,i,_,plain,uniform⟩
  obtain ⟨d,ne⟩ := Classical.not_forall.mp uniform
  have u : Plain r d := Classical.byContradiction fun n => ne fun a => False.elim (n a)
  have e : Same d s i := Classical.byContradiction fun n => ne fun _ a => False.elim (n a)
  let p := (c.out d i).1
  have mem : p ∈ ps := covers d u e _ (Nat.le_refl i)
  have smaller : ∀ t, Plain r t → Same t s (i+1) → ∀ j, i+1 ≤ j → (c.out t j).1 ∈ ps.erase p := by
    intro t b eq j lt
    have prior : Same t s i := fun k l => eq k (by omega)
    have diff : (c.out t j).1 ≠ p := by
      intro z
      have w := (v.safe d).1 i
      rw [(v.localIn d s i e).1,← (v.localIn t s i prior).1] at w
      rcases (v.safe t).2 i j lt (by change c.wait t i (c.out t j).1; rw [z]; exact w) with ⟨k,_,_,yes⟩|⟨_,q⟩
      · exact Nat.not_le_of_gt (b k) (of_decide_eq_true yes)
      exact ne (fun _ _ => z.symm.trans (q.symm.trans (congrArg Prod.fst (v.localOut t s i eq))))
    exact (List.mem_erase_of_ne diff).mpr (covers _ b prior _ (by omega))
  exact fixed v (ps.erase p) (i+1) s plain smaller
termination_by ps.length
decreasing_by
  classical
  change (ps.erase p).length < _
  have l := List.length_pos_of_mem mem
  rw [List.length_erase_of_mem mem]
  omega

theorem count {n m : Nat} (f : Fin n → Fin m) (inj : ∀ i j, f i = f j → i = j) : n ≤ m := by
  have d : ((List.finRange n).map f).Nodup :=
    List.pairwise_map.mpr (List.Pairwise.imp (fun {i j} ne e => ne (inj i j e)) (List.nodup_finRange n))
  have l := d.length_le_of_subset (l₂ := List.finRange m) (fun {x} _ => List.mem_finRange x)
  simpa using l

theorem width {k d} {c : Code a (Fin k) (Fin d)} (v : Valid r c) (pos : 0 < r) (le : r ≤ a) :
    r ≤ d := by
  obtain ⟨h,i,p,_,m⟩ := fixed r c v (List.finRange k) 0 (fun _ => ⟨0,by omega⟩)
    (fun _ => pos) (fun _ _ _ _ _ => List.mem_finRange _)
  let x : Fin r → Fin a := fun x => ⟨x.val,by omega⟩
  have one (y : Fin r) : (c.out (put h i (x y)) i).1 = p := by
    apply m _ _ (earlier _ _ _)
    intro j
    simp only [put]
    split
    · exact y.isLt
    exact ‹Plain r h› j
  apply count (fun y : Fin r => (c.out (put h i (x y)) i).2)
  intro y z e
  exact Fin.ext (congrArg (@Fin.val a) (separate r c v h i (Prod.ext ((one y).trans (one z).symm) e)))


theorem spare (v : Valid r c) (pos : 0 < r) (more : r < a) :
    ∃ p, ∀ t, (c.out t 0).1 ≠ p := by
  let h : Stream a := fun i => if i = 0 then ⟨r,more⟩ else ⟨0,by omega⟩
  refine ⟨(c.out h 1).1,?_⟩
  intro t eq
  have w := (v.safe t).1 0
  change c.wait t 0 (c.out t 0).1 at w
  rw [(v.localIn _ h 0 (by intro j l; omega)).1,eq] at w
  have no : ¬ paid (turns r h) 0 1 := by
    rintro ⟨k,l,u,e⟩
    rw [show k = 1 by omega] at e
    simp [turns,h,Nat.not_le_of_gt pos] at e
  rcases (v.safe h).2 0 1 (by omega) w with m | ⟨(⟨_,e⟩|m),_⟩
  · exact no m
  · simp [turns,h] at e
  exact no m

def skip {k} (p q : Fin (k+1)) : Nat := if q.val < p.val then q.val else q.val - 1

theorem space {k d} {c : Code a (Fin (k+1)) (Fin d)} (v : Valid r c) (pos : 0 < r)
    (more : r < a) : a ≤ k * d := by
  obtain ⟨p,omitted⟩ := spare r c v pos more
  let o (x : Fin a) := c.out (fun _ => x) 0
  have diff (x : Fin a) : (o x).1 ≠ p := omitted _
  have sep (x y : Fin a) (e : o x = o y) : x = y := by
    unfold o at e
    have h := v.lossless (fun _ => x) 0
    rw [(v.localIn _ (fun _ => y) 0 (by intro j l; omega)).2,e,v.lossless] at h
    exact Fin.ext h.symm
  let ix (x : Fin a) := skip p (o x).1
  have fit (x) : ix x < k := by
    have m := diff x
    unfold ix skip
    split <;> omega
  have pack (x y) (lt : ix x < ix y) :
      ix x * d + (o x).2.val < ix y * d := by
    have h := Nat.mul_le_mul_right d lt
    rw [Nat.succ_mul] at h
    omega
  apply count (fun x => ⟨ix x * d + (o x).2.val,by
    have h := Nat.mul_le_mul_right d (fit x)
    rw [Nat.succ_mul] at h
    omega⟩)
  intro x y e
  simp only [Fin.mk.injEq] at e
  rcases Nat.lt_trichotomy (ix x) (ix y) with l|u|l
  · have h := pack x y l
    omega
  · apply sep
    apply Prod.ext
    · have m := diff x
      have n := diff y
      unfold ix skip at u
      split at u <;> split at u <;> omega
    rw [u] at e
    exact Fin.ext (by omega)
  have h := pack y x l
  omega

end Koto.FurlBound
