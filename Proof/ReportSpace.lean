import Proof.ReportSearch

/-! Which supports admit a least report for every deterministic decision?
Worlds here are distinct observable tuples. No product closure is assumed. -/
namespace Koto.ReportSpace
open ReportKernel

structure Space (I X W C : Type) where
  read : W → I → X
  context : W → C
  separates : ∀ u v, context u = context v → (∀ i, read u i = read v i) → u = v

variable {I X W C D : Type} (s : Space I X W C) {old : Kernel I X}

def request (f : W → D) : Task I X W C D :=
  ⟨s.read,s.context,fun w d => d = f w⟩

def Line (i : I) (u v : W) : Prop :=
  s.context u = s.context v ∧ ∀ j, j ≠ i → s.read u j = s.read v j

/-- Any line containing two distinct values of an old class contains
every value of that class. Singleton sections can remain singletons. -/
def Filled (k : Kernel I X) : Prop :=
  ∀ i u v, Line s i u v → s.read u i ≠ s.read v i → k i (s.read u i) (s.read v i) →
    ∀ b, k i (s.read u i) b → ∃ t, Line s i u t ∧ s.read t i = b

/-- With context and retained reports fixed, some differing site can
take its final value without changing any other site. -/
def Toward (k : Kernel I X) : Prop :=
  ∀ u v, s.context u = s.context v → (∀ i, k i (s.read u i) (s.read v i)) → u ≠ v →
    ∃ i t, s.read u i ≠ s.read v i ∧ Line s i u t ∧ s.read t i = s.read v i

def agree (k : Kernel I X) (f : W → D) : Kernel I X :=
  fun i a b => k i a b ∧ ∀ u v, Line s i u v → s.read u i = a → s.read v i = b → f u = f v

private theorem reverse {i u v} (h : Line s i u v) : Line s i v u :=
  ⟨h.1.symm,fun j n => (h.2 j n).symm⟩

private theorem identical {i u v} (h : Line s i u v) (eq : s.read u i = s.read v i) : u = v := by
  apply s.separates u v h.1
  intro j
  by_cases ji : j = i
  · exact ji.symm ▸ eq
  · exact h.2 j ji

private theorem constant {f : W → D} {r} (valid : Valid r)
    (ok : Works (request s f) r) {u v} (ctx : s.context u = s.context v)
    (h : ∀ i, r i (s.read u i) (s.read v i)) : f u = f v := by
  obtain ⟨_,hd⟩ := ok u
  exact (hd u rfl (fun i => (valid i).refl _)).symm.trans (hd v ctx h)

/-- For an exact decision all individually permissible merges can be read
directly from pairs of worlds differing at one site. -/
theorem local_iff (vo : Valid old) (f : W → D) (i a b) :
    possible (request s f) old i a b ↔ agree s old f i a b := by
  constructor
  · intro h
    obtain ⟨r,vr,_,ok,ab⟩ := (possible_iff _ vo i a b).mp h
    refine ⟨h.1,fun u v line ua vb => constant s vr ok line.1 ?_⟩
    intro j
    by_cases ji : j = i
    · subst j
      rwa [ua,vb]
    · rw [line.2 j ji]
      exact (vr j).refl _
  · rintro ⟨ab,h⟩
    refine ⟨ab,fun u => ⟨f u,fun v ctx same => ?_⟩⟩
    have line : Line s i u v :=
      ⟨ctx,fun j ne => (same j).resolve_right (fun e => ne e.1)⟩
    change f u = f v
    rcases same i with eq | ⟨_,ua | ub, va | vb⟩
    · rw [identical s line eq]
    · rw [identical s line (ua.trans va.symm)]
    · exact h u v line ua vb
    · exact (h v u (reverse s line) va ub).symm
    · rw [identical s line (ub.trans vb.symm)]

private theorem valid_agree (vo : Valid old) (filled : Filled s old) (f : W → D) :
    Valid (agree s old f) := by
  intro i
  constructor
  · exact fun a => ⟨(vo i).refl _,fun _ _ h x y => congrArg f (identical s h (x.trans y.symm))⟩
  · exact fun h => ⟨(vo i).symm h.1,fun u v l x y => (h.2 v u (reverse s l) y x).symm⟩
  · rintro a b c ab bc
    have ac := (vo i).trans ab.1 bc.1
    refine ⟨ac,fun u v line ua vc => ?_⟩
    by_cases eq : s.read u i = s.read v i
    · rw [identical s line eq]
    obtain ⟨t,ut,tb⟩ := filled i u v line eq (by rwa [ua,vc]) b (by rw [ua]; exact ab.1)
    have tv : Line s i t v :=
      ⟨ut.1.symm.trans line.1,fun j n => (ut.2 j n).symm.trans (line.2 j n)⟩
    exact (ab.2 u t ut ua tb).trans (bc.2 t v tv tb vc)

private theorem works_agree (sites : Domain I) (toward : Toward s old)
    (f : W → D) (valid : Valid (agree s old f)) : Works (request s f) (agree s old f) := by
  classical
  have eq (n : Nat) (js : List I) (u v : W) (bound : js.length ≤ n)
      (ctx : s.context u = s.context v)
      (same : ∀ i, agree s old f i (s.read u i) (s.read v i))
      (cover : ∀ i, s.read u i ≠ s.read v i → i ∈ js) : f u = f v := by
    induction n generalizing js u with
    | zero =>
      apply congrArg f
      apply s.separates u v ctx
      intro i
      exact Classical.byContradiction fun ne => Nat.not_le_of_lt (List.length_pos_of_mem (cover i ne)) bound
    | succ n ih =>
      by_cases e : u = v
      · rw [e]
      obtain ⟨i,t,ne,line,hit⟩ := toward u v ctx (fun j => (same j).1) e
      have mem := cover i ne
      apply ((same i).2 u t line rfl hit).trans
      apply ih (js.erase i) t (by rw [List.length_erase_of_mem mem]; omega) (line.1.symm.trans ctx)
      · intro j
        by_cases ji : j = i
        · subst j
          rw [hit]
          exact (valid i).refl _
        · rw [← line.2 j ji]
          exact same j
      · intro j diff
        have neji : j ≠ i := fun e => diff (e.symm ▸ hit)
        exact (List.mem_erase_of_ne neji).mpr (cover j (fun e => diff ((line.2 j neji).symm.trans e)))
  exact fun u => ⟨f u,fun v ctx same =>
    eq _ sites.elems u v (Nat.le_refl _) ctx same (fun i _ => sites.covers i)⟩

/-- The geometry of the observations alone suffices, even for decisions
with an infinite set of results. -/
theorem synthesize (sites : Domain I) (vo : Valid old) (filled : Filled s old)
    (toward : Toward s old) (f : W → D) :
    Least (request s f) old (agree s old f) := by
  have eq : possible (request s f) old = agree s old f :=
    funext fun i => funext fun a => funext fun b => propext (local_iff s vo f i a b)
  have valid := valid_agree s vo filled f
  have works := works_agree s sites toward f valid
  rw [← eq] at valid works ⊢
  exact build _ vo valid works

variable [DecidableEq W]

def point (u v : W) := decide (u = v)

def Points (k : Kernel I X) :=
  ∀ u, ∃ r, Least (request s (point u)) k r

/-- A forced distinction for a singleton predicate must be witnessed
on a line through that very point. -/
private theorem neighbor (u : W)
    {i a b} (ab : old i a b) (forced : ¬ agree s old (point u) i a b) :
    ∃ t, Line s i u t ∧ ((s.read u i = a ∧ s.read t i = b) ∨
      (s.read u i = b ∧ s.read t i = a)) := by
  apply Classical.byContradiction
  intro absent
  apply forced
  refine ⟨ab,fun x y line xa yb => ?_⟩
  by_cases ux : u = x
  · subst x
    exact False.elim (absent ⟨y,line,.inl ⟨xa,yb⟩⟩)
  by_cases uy : u = y
  · subst y
    exact False.elim (absent ⟨x,reverse s line,.inr ⟨yb,xa⟩⟩)
  simp [point,ux,uy]

private theorem point_ok (vo : Valid old) (points : Points s old) (u : W) :
    Valid (agree s old (point u)) ∧ Works (request s (point u)) (agree s old (point u)) := by
  have h := (least_iff _ vo).mp (points u)
  rwa [show agree s old (point u) = possible (request s (point u)) old from
    funext fun i => funext fun a => funext fun b => propext (local_iff s vo (point u) i a b).symm]

theorem filled_of_points (vo : Valid old) (points : Points s old) : Filled s old := by
  intro i u v line ne uv b ub
  by_cases same : s.read u i = b
  · exact ⟨u,⟨rfl,fun _ _ => rfl⟩,same⟩
  by_cases other : s.read v i = b
  · exact ⟨v,line,other⟩
  have vb : agree s old (point u) i (s.read v i) b := by
    apply Classical.byContradiction
    intro h
    obtain ⟨_,_,⟨e,_⟩ | ⟨e,_⟩⟩ := neighbor s u ((vo i).trans ((vo i).symm uv) ub) h
    · exact ne e
    · exact same e
  have no : ¬ agree s old (point u) i (s.read u i) b := by
    intro h
    have e := (point_ok s vo points u).1 i
    have bad := (e.trans h (e.symm vb)).2 u v line rfl rfl
    have diff : u ≠ v := fun eq => ne (eq ▸ rfl)
    simp [point,diff] at bad
  obtain ⟨t,ut,⟨_,e⟩ | ⟨e,_⟩⟩ := neighbor s u ub no
  · exact ⟨t,ut,e⟩
  · exact False.elim (same e)

theorem toward_of_points (vo : Valid old) (points : Points s old) : Toward s old := by
  intro u v ctx same ne
  obtain ⟨valid,works⟩ := point_ok s vo points u
  have diff : ¬ ∀ i, agree s old (point u) i (s.read u i) (s.read v i) := by
    intro h
    have bad := constant s valid works ctx h
    simp [point,ne] at bad
  obtain ⟨i,forced⟩ := Classical.not_forall.mp diff
  have neq : s.read u i ≠ s.read v i := by
    intro eq
    rw [eq] at forced
    exact forced ((valid i).refl _)
  obtain ⟨t,ut,⟨_,e⟩ | ⟨e,_⟩⟩ := neighbor s u (same i) forced
  · exact ⟨i,t,neq,ut,e⟩
  · exact False.elim (neq e)

/-- It is enough to test one predicate per observation tuple. The least
kernel is derived separately for each future request. -/
theorem points_iff (sites : Domain I) (vo : Valid old) :
    Points s old ↔ Filled s old ∧ Toward s old := by
  refine ⟨fun h => ⟨filled_of_points s vo h,toward_of_points s vo h⟩,?_⟩
  exact fun h u => ⟨_,synthesize s sites vo h.1 h.2 (point u)⟩

theorem universal_iff (sites : Domain I) (vo : Valid old) :
    (∀ (Y : Type) (f : W → Y), ∃ r, Least (request s f) old r) ↔ Points s old := by
  constructor
  · exact fun h u => h Bool (point u)
  · intro h Y f
    obtain ⟨filled,toward⟩ := (points_iff s sites vo).mp h
    exact ⟨_, synthesize s sites vo filled toward f⟩

section Finite
variable [DecidableEq I] [DecidableEq X] [DecidableEq C] {Y : Type} [DecidableEq Y]
  (sites : Domain I) (inputs : Domain X) (worlds : Domain W) (saved : I → X → Y)

private instance (u v : W) (b : Bool) : Decidable ((request s (point u)).accepts v b) :=
  inferInstanceAs (Decidable (b = point u v))

private def bits : Domain Bool := ⟨[false,true],by decide⟩

def checkSpace :=
  worlds.elems.all fun u => admitsLeast (request s (point u)) sites inputs worlds bits saved

theorem checkSpace_iff :
    checkSpace s sites inputs worlds saved = true ↔
      ∀ (Z : Type) (f : W → Z), ∃ r, Least (request s f) (ker saved) r := by
  rw [universal_iff s sites (valid_ker saved)]
  simp only [checkSpace,List.all_eq_true,admitsLeast_iff,Points]
  exact ⟨fun h u => h u (worlds.covers u),fun h u _ => h u⟩

end Finite
end Koto.ReportSpace
