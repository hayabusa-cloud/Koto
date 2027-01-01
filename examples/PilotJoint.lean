import PilotChannel

/-! Interleave two private machines in any fixed order consuming both.
The receiver needs the support of the joint residuals, which can be
smaller than the product of their individual alphabet sizes. -/
namespace Koto.Pilot
open Mosaic
variable {S H : Type} {n k : Nat}
  {b : Block S n} {c : Block H n} {a : Block (S × H) n}
  {P : S → Prop} {R : H → Prop} {J : S × H → Prop}
  {m l t : Nat} {x : S → Nat} {y : H → Nat}

def onLeft (f : Move S n) : Move (S × H) n :=
  fun p i => ((f p.1 i).1,(f p.1 i).2,p.2)

def onRight (g : Move H n) : Move (S × H) n :=
  fun p i => ((g p.2 i).1,p.1,(g p.2 i).2)

inductive Interleaves : Block S n → Block H n → Block (S × H) n → Prop
  | done : Interleaves [] [] []
  | left {b : Block S n} {c : Block H n} {a : Block (S × H) n} (f : Move S n) : Interleaves b c a →
      Interleaves (f::b) c (onLeft f::a)
  | right {b : Block S n} {c : Block H n} {a : Block (S × H) n} (g : Move H n) : Interleaves b c a →
      Interleaves b (g::c) (onRight g::a)

theorem factors [NeZero n] (h : Interleaves b c a) (q r : S × H) :
    Agree a q r ↔ Agree b q.1 r.1 ∧ Agree c q.2 r.2 := by
  induction h generalizing q r with
  | done => exact ⟨fun _ => ⟨fun _ => rfl,fun _ => rfl⟩,fun _ _ => rfl⟩
  | left f _ ih =>
    rw [split,split (f:=f)]
    constructor
    · intro e
      exact ⟨fun i => ⟨(e i).1,((ih _ _).mp (e i).2).1⟩,((ih _ _).mp (e 0).2).2⟩
    rintro ⟨d,z⟩ i
    exact ⟨(d i).1,(ih _ _).mpr ⟨(d i).2,z⟩⟩
  | right g _ ih =>
    rw [split,split (f:=g)]
    constructor
    · intro e
      exact ⟨((ih _ _).mp (e 0).2).1,fun i => ⟨(e i).1,((ih _ _).mp (e i).2).2⟩⟩
    rintro ⟨z,d⟩ i
    exact ⟨(d i).1,(ih _ _).mpr ⟨z,(d i).2⟩⟩

/-- Componentwise coverage suffices even when the cheaper program can
use arbitrary correlations in its own population. -/
theorem linked [NeZero n] (h : Interleaves b c a)
    {L : S × H → Prop} {home : Fin k} {G : Goal k}
    (sub : ∀ q, J q → ∃ r, L r ∧ Agree b q.1 r.1 ∧ Agree c q.2 r.2)
    (can : Can a L home G) : Can a J home G := by
  apply can.pull rfl
  intro q u
  obtain ⟨r,v,w⟩ := sub q u
  exact ⟨r,v,(factors h q r).mpr w⟩

structure Alphabet (b : Block S n) (P : S → Prop) (m : Nat) (x : S → Nat) : Prop where
  fits : ∀ q, P q → x q < m
  faithful : ∀ q, P q → ∀ r, P r → (x q = x r ↔ Agree b q r)
  full : ∀ i, i < m → ∃ q, P q ∧ x q = i

theorem alphabet (b : Block S n) (P : S → Prop) :
    ∃ m x, Alphabet b P m x := by
  classical
  obtain ⟨m,⟨e,bound,ok⟩,least⟩ := minimumCapacity b P
  let occurs := fun v => ∃ q, P q ∧ play b q = v
  let letter := fun v => if u : occurs v then e (Classical.choose u) else 0
  let enc := fun q => letter (play b q)
  have rep (q) (p : P q) : ∃ r, P r ∧ play b r = play b q ∧ enc q = e r := by
    have u : occurs (play b q) := ⟨q,p,rfl⟩
    obtain ⟨a,d⟩ := Classical.choose_spec u
    exact ⟨_,a,d,by simp [enc,letter,u]⟩
  have fit (q) (p : P q) : enc q < m := by
    obtain ⟨r,v,_,d⟩ := rep q p
    exact d.symm ▸ bound r v
  have same (q) (p : P q) (r) (v : P r) : enc q = enc r ↔ Agree b q r := by
    refine ⟨?_,fun z => congrArg letter (funext z)⟩
    intro z w
    obtain ⟨q',p',a,d⟩ := rep q p
    obtain ⟨r',v',t,u⟩ := rep r v
    rw [← a,← t]
    exact ok _ p' _ v' (d.symm.trans (z.trans u)) w
  refine ⟨m,enc,fit,same,?_⟩
  intro i small
  apply Classical.byContradiction
  intro missed
  have ne (q) (p : P q) : enc q ≠ i := fun z => missed ⟨q,p,z⟩
  have low := least (m-1) ⟨fun q => omitLetter i (enc q),
    fun q p => (shrinkLetter small (fit q p) (ne q p) (ne q p)).1,
    fun q p r v z => (same q p r v).mp
      ((shrinkLetter small (fit q p) (ne q p) (ne r v)).2 z)⟩
  omega

open scoped Classical in
noncomputable def support (P : S → Prop) (x : S → Nat) (m : Nat) :=
  (List.range m).filter fun i => decide (∃ q, P q ∧ x q = i)

theorem inSupport {i : Nat} :
    i ∈ support P x m ↔ i < m ∧ ∃ q, P q ∧ x q = i := by
  simp [support]

theorem count (fit : ∀ q, P q → x q < m)
    (faith : ∀ q, P q → ∀ r, P r → (x q = x r ↔ Agree b q r)) :
    Encodes b P t ↔ (support P x m).length ≤ t := by
  classical
  let keys := support P x m
  have incl (q) (u : P q) : x q ∈ keys := inSupport.mpr ⟨fit q u,q,u,rfl⟩
  constructor
  · rintro ⟨enc,lim,ok⟩
    let pick := fun i => if a : i ∈ keys then enc (Classical.choose (inSupport.mp a).2) else 0
    have witnessAt (i) (u : i ∈ keys) : ∃ q, P q ∧ x q = i ∧ pick i = enc q := by
      obtain ⟨p,z⟩ := Classical.choose_spec (inSupport.mp u).2
      exact ⟨_,p,z,by simp [pick,u]⟩
    have nd : keys.Nodup := List.Pairwise.filter _ List.nodup_range
    have uniq : (keys.map pick).Nodup := by
      apply List.pairwise_map.mpr
      apply List.Pairwise.imp_of_mem _ nd
      intro i j u v diff eq
      obtain ⟨q,p,d,z⟩ := witnessAt i u
      obtain ⟨r,w,f,s⟩ := witnessAt j v
      exact diff (d.symm.trans (((faith q p r w).mpr
        (ok q p r w (z.symm.trans (eq.trans s)))).trans f))
    have sub : keys.map pick ⊆ List.range t := by
      intro i u
      obtain ⟨j,v,rfl⟩ := List.mem_map.mp u
      obtain ⟨q,p,_,d⟩ := witnessAt j v
      rw [d]
      exact List.mem_range.mpr (lim q p)
    simpa [keys] using uniq.length_le_of_subset sub
  intro enough
  refine ⟨fun q => number (x q) keys,?_,?_⟩
  · intro q u
    exact Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp (readNumber (incl q u))).choose enough
  intro q u r v eq
  have d := readNumber (incl q u)
  change number (x q) keys = number (x r) keys at eq
  rw [eq,readNumber (incl r v)] at d
  exact (faith q u r v).mp (Option.some.inj d).symm

def pairIndex (x : S → Nat) (y : H → Nat) (m : Nat) (q : S × H) :=
  x q.1 + m*y q.2

theorem joined [NeZero n] (h : Interleaves b c a)
    (u : Alphabet b P m x) (v : Alphabet c R l y)
    (joint : ∀ q, J q → P q.1 ∧ R q.2) :
    Encodes a J t ↔ (support J (pairIndex x y m) (m*l)).length ≤ t := by
  apply count
  · intro q p
    exact joinRank (u.fits _ (joint q p).1) (v.fits _ (joint q p).2)
  intro q p r w
  rw [factors h,← u.faithful _ (joint q p).1 _ (joint r w).1,
    ← v.faithful _ (joint q p).2 _ (joint r w).2]
  refine ⟨uniqueRank (u.fits _ (joint q p).1) (u.fits _ (joint r w).1),?_⟩
  rintro ⟨d,e⟩
  simp [pairIndex,d,e]

theorem cartesian [NeZero n] (h : Interleaves b c a)
    (u : Alphabet b P m x) (v : Alphabet c R l y) :
    Encodes a (fun q => P q.1 ∧ R q.2) t ↔ m*l ≤ t := by
  classical
  let joint := fun q : S × H => P q.1 ∧ R q.2
  have e : support joint (pairIndex x y m) (m*l) = List.range (m*l) := by
    unfold support
    apply List.filter_eq_self.mpr
    intro i d
    apply decide_eq_true
    have fit := List.mem_range.mp d
    have pos : 0 < m := by
      cases m with
      | zero => simp at fit
      | succ => omega
    obtain ⟨a,b⟩ := splitRank i fit pos
    obtain ⟨q,p,z⟩ := u.full _ a
    obtain ⟨r,w,f⟩ := v.full _ b
    exact ⟨(q,r),⟨p,w⟩,by simp [pairIndex,z,f,Nat.mod_add_div]⟩
  rw [joined (J:=joint) h u v (fun _ g => g),e,List.length_range]

theorem transferSupport [NeZero n] {r : Nat} (pos : 0 < r)
    {first : Move (S × H) n} (h : Interleaves b c (first::a))
    (u : Alphabet b P m x) (v : Alphabet c R l y)
    (joint : ∀ q, J q → P q.1 ∧ R q.2) :
    Can (first::a) J (Fin.last r) (evacuate (Fin.last r) t) ↔
      (support J (pairIndex x y m) (m*l)).length ≤ r*t :=
  (channels pos).trans (joined h u v joint)

end Koto.Pilot
