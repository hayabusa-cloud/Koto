import Proof.Pool

/-! One extra bit at one local observation. The old report stays
    recoverable since the new code zero can only stand for that key. -/
namespace Koto.Role.Pool.Probe

variable {n : Nat} {f : Delta n} {root : Cut} {rows : Table n}
    {v : View n} {bad : List (Key n)} {k : Key n} {test : Cut → Bool}

def refineAt (v : View n) (k : Key n) (test : Cut → Bool) : View n :=
  fun s i => if (i,phase s i,v s i) = k ∧ test s then 0 else v s i + 1

def allow (bad : List (Key n)) : Policy n :=
  fun i j d => match d with
    | 0 => true
    | m+1 => permit bad i j m

theorem allows_iff (s : Cut) (i : Fin n) :
    allow bad i (phase s i) (refineAt v k test s i) = true ↔
      permit bad i (phase s i) (v s i) = true ∨ ((i,phase s i,v s i) = k ∧ test s) := by
  unfold refineAt
  split <;> simp_all [allow]

abbrev Stranded (v : View n) (bad : List (Key n)) (a : Row n) :=
  a.remaining ≠ some 0 ∧ ¬ Covered a v (permit bad)

abbrev Available (v : View n) (k : Key n) (a : Row n) :=
  phase a.cut k.1 = k.2.1 ∧ v a.cut k.1 = k.2.2 ∧ (edge a k.1).isSome = true

/-- The only additional permission is at k when the test succeeds. -/
theorem sufficient (h : Valid f root rows) (safe : Safe rows v (permit bad))
    (loss : ∀ a ∈ rows, Loses v k a → test a.cut = false)
    (need : ∀ a ∈ rows, Stranded v bad a → Available v k a ∧ test a.cut = true) :
    Preserves f root (refineAt v k test) (allow bad) := by
  apply (preserves_iff h _).mpr
  constructor
  · intro a mem i on yes
    rcases (allows_iff _ _).mp yes with old | ⟨eq,pass⟩
    · exact safe a mem i on old
    subst k
    cases g : grant a i with
    | true => rfl
    | false => exact Bool.noConfusion (pass.symm.trans (loss a mem ⟨rfl,rfl,on,g⟩))
  · intro a mem live
    by_cases c : Covered a v (permit bad)
    · obtain ⟨i,on,yes⟩ := c
      exact ⟨i,on,(allows_iff _ _).mpr (.inl yes)⟩
    obtain ⟨⟨ph,d,on⟩,pass⟩ := need a mem ⟨live,c⟩
    exact ⟨k.1,on,(allows_iff _ _).mpr (.inr ⟨by rw [ph,d],pass⟩)⟩

/-- Any preserving policy has to distinguish every stranded cut from
    every losing occurrence of the selected key. Other actions there
    still have indistinguishable losing witnesses of their own. -/
theorem distinguish (h : Valid f root rows) (why : Justified rows v bad)
    (ok : Possible f root (refineAt v k test))
    {a b : Row n} (ma : a ∈ rows) (need : Stranded v bad a)
    (mb : b ∈ rows) (loss : Loses v k b) :
    test a.cut ≠ test b.cut := by
  intro same
  obtain ⟨p,pres⟩ := ok
  obtain ⟨safe,total⟩ := (preserves_iff h _).mp pres
  obtain ⟨i,on,yes⟩ := total a ma need.1
  have forbidden : (i,phase a.cut i,v a.cut i) ∈ bad := by
    exact Classical.byContradiction fun old => need.2 ⟨i,on,decide_eq_true old⟩
  have clash (c : Row n) (mc : c ∈ rows)
      (mistake : Loses v (i,phase a.cut i,v a.cut i) c)
      (eq : (i,phase a.cut i,v a.cut i) = k → test a.cut = test c.cut) : False := by
    obtain ⟨ph,d,enabled,no⟩ := mistake
    have sameView : refineAt v k test c.cut i = refineAt v k test a.cut i := by
      simp only [refineAt,ph,d]
      by_cases hit : (i,phase a.cut i,v a.cut i) = k
      · rw [eq hit]
      · simp [hit]
    exact Bool.noConfusion (no.symm.trans
      (safe c mc i enabled (by rw [sameView,ph]; exact yes)))
  by_cases hit : (i,phase a.cut i,v a.cut i) = k
  · exact clash b mb (hit.symm ▸ loss) (fun _ => same)
  obtain ⟨c,mc,m⟩ := why _ forbidden
  exact clash c mc m (fun e => (hit e).elim)

/-- The two nearest endpoints must be attained. A losing witness
    chosen only to justify withholding k need not be the nearest. -/
abbrev Bounds (rows : Table n) (v : View n) (bad : List (Key n)) (k : Key n)
    (depth : Cut → Nat) (below : Bool) (lo hi : Nat) :=
  lo < hi ∧
  (∀ a ∈ rows, Loses v k a → if below then hi ≤ depth a.cut else depth a.cut ≤ lo) ∧
  (∀ a ∈ rows, Stranded v bad a → Available v k a ∧
    (if below then depth a.cut ≤ lo else hi ≤ depth a.cut)) ∧
  (∃ a ∈ rows, Stranded v bad a ∧ depth a.cut = (if below then lo else hi)) ∧
  (∃ a ∈ rows, Loses v k a ∧ depth a.cut = (if below then hi else lo))

def compareDepth (depth : Cut → Nat) (below : Bool) (t : Nat) (s : Cut) : Bool :=
  decide (depth s < t) == below

variable {depth : Cut → Nat} {below : Bool} {lo hi t : Nat}

theorem controller (h : Valid f root rows) (safe : Safe rows v (permit bad))
    (bounds : Bounds rows v bad k depth below lo hi) (inside : lo < t ∧ t ≤ hi) :
    Preserves f root (refineAt v k (compareDepth depth below t)) (allow bad) := by
  apply sufficient h safe
  · intro a mem no
    have bound := bounds.2.1 a mem no
    cases below <;> simp [compareDepth] at bound ⊢ <;> omega
  · intro a mem openRow
    obtain ⟨on,bound⟩ := bounds.2.2.1 a mem openRow
    refine ⟨on,?_⟩
    cases below <;> simp [compareDepth] at bound ⊢ <;> omega

/-- The threshold interval is exact even if the host replaces the
    policy by an arbitrary function of the same observations. -/
theorem interval (h : Valid f root rows) (why : Justified rows v bad)
    (safe : Safe rows v (permit bad)) (bounds : Bounds rows v bad k depth below lo hi)
    (t : Nat) :
    Possible f root (refineAt v k (compareDepth depth below t)) ↔ lo < t ∧ t ≤ hi := by
  refine ⟨fun ok => ?_,fun inside => ⟨_,controller h safe bounds inside⟩⟩
  obtain ⟨lt,_,_,⟨a,ma,needed,x⟩,⟨b,mb,loss,y⟩⟩ := bounds
  have diff := distinguish h why ok ma needed mb loss
  cases below <;> simp [compareDepth,x,y] at diff <;> grind

end Koto.Role.Pool.Probe
