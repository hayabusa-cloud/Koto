import Proof.RoleGuard

/-! A set of current counts that decides open replacement at every held cut.
For one change, a different participant's delayed report can also suffice. -/
namespace Koto.Link.Buffered.RolePublishers
open Koto.Lifetime.Causal (Below)
open RoleGuard (Point pos check)
open Resize.Reports (Passes maxima)
variable {n : Nat}

def At (cap : Capacity) (s : Room n) (lo hi x : Point n) : Prop :=
  ∃ w u, Run cap s w u ∧ pos w = x ∧ Below lo x ∧ Below x hi

private def bump (r : Point n) (i : Fin n) : Point n :=
  fun j => if j = i then r j + 1 else r j

private def clip (x : Point n) : Positions :=
  fun j => if h : j < n then x ⟨j,h⟩ else 0

/-- For a maximal bad cut, test only its immediate successors. The upper
bound keeps the changing participant at its committed position. -/
def publishers (cap : Capacity) (s : Room n) (ref : List Turn) (hi : Point n)
    (bad : List (Point n)) : List (Fin n) :=
  let rs := maxima bad
  (List.finRange n).filter fun i => rs.any fun r =>
    decide (r i < hi i) && accepts cap s (slice (clip (bump r i)) ref)

private theorem clipped {cap} {s f : Room n} {ref} (reference : Run cap s ref f)
    (stop : Stopped cap f) (fits : Fits cap s.queues)
    {x : Point n} (limit : Below x (pos ref)) :
    accepts cap s (slice (clip x) ref) = true ↔ ∃ w u, Run cap s w u ∧ pos w = x := by
  constructor
  · intro ok
    refine ⟨_,_,checked_run ok,funext fun i => ?_⟩
    have le : x i ≤ (localWord i ref).length := limit i
    simp [pos,slice_local,clip,i.isLt,Nat.min_eq_left le]
  · rintro ⟨w,u,path,rfl⟩
    rw [cut_check reference fits,← cut_iff reference fits]
    refine ⟨_,_,path,fun i => ?_⟩
    by_cases small : i < n
    · obtain ⟨tail,eq⟩ := ((prefix_iff reference stop w).mp ⟨u,path⟩).2.2 ⟨i,small⟩
      change localWord i w ++ tail = localWord i ref at eq
      simp [clip,small,pos,← eq]
    · simp only [clip,dite_eq_right small,List.take_zero]
      apply List.filterMap_eq_nil_iff.mpr
      intro e mem
      have legal := e.actor_lt (List.all_eq_true.mp ((run_iff ..).mp path).1 e mem)
      simp [Turn.view,show i ≠ e.actor by omega]

private theorem forward {r : Point n} (i : Fin n) : Below r (bump r i) := by
  intro j
  unfold bump
  split <;> omega

private theorem under {r hi : Point n} (within : Below r hi) {i} (lt : r i < hi i) :
    Below (bump r i) hi := by
  intro j
  by_cases eq : j = i
  · subst j; simpa [bump] using Nat.succ_le_of_lt lt
  · simpa [bump,eq] using within j

/-- A point outside the down-set of a reachable row crosses a coordinate
that can advance at the row itself. Otherwise that row is already the
greatest execution under their pointwise maximum. -/
private theorem escape {cap} {s : Room n} {lo hi r x}
    (start : At cap s lo hi r) (now : At cap s lo hi x) (out : ¬ Below x r) :
    ∃ i, r i < x i ∧ At cap s lo hi (bump r i) := by
  obtain ⟨z,v,last,rfl,low,bound⟩ := start
  obtain ⟨w,u,path,rfl,_,high⟩ := now
  have ok := (accepts_iff s z).mpr ⟨v,last⟩
  let r : Point n := pos z
  let x : Point n := pos w
  let joint : Point n := fun i => max (r i) (x i)
  have next : ∃ i : Fin n, ready cap (after cap s z) i = true ∧ r i < x i := by
    apply Classical.byContradiction
    intro no
    have full : RoleGuard.full cap s joint z = true := by
      unfold RoleGuard.full
      refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨ok,?_⟩,?_⟩
      · exact List.all_eq_true.mpr fun i _ => decide_eq_true (Nat.le_max_left (r i) (x i))
      · apply List.all_eq_true.mpr
        intro i _
        cases active : ready cap (after cap s z) i with
        | false => rfl
        | true =>
          have le : x i ≤ r i := Nat.le_of_not_gt fun lt => no ⟨i,active,lt⟩
          exact decide_eq_true (Nat.max_eq_left le).symm
    exact out ((RoleGuard.greatest full).2.2 path (fun i => Nat.le_max_right _ _))
  obtain ⟨i,readyI,lt⟩ := next
  obtain ⟨e,t,step,actor⟩ := RoleGuard.step_of_ready readyI
  refine ⟨i,lt,_,t,(checked_run ok).append (.cons step .nil),?_,
    fun j => Nat.le_trans (low j) (forward i j),under bound (Nat.lt_of_lt_of_le lt (high i))⟩
  funext j
  by_cases same : j = i
  · subst j; simp [bump,pos,localWord,Turn.view,actor]
  · have ne : j.val ≠ i.val := fun h => same (Fin.ext h)
    simp [bump,pos,localWord,Turn.view,actor,ne,same]

def restrictTo (readers : List (Fin n)) (x : Point n) : Point n :=
  fun i => if i ∈ readers then x i else 0

/-- Any decision procedure with access only to these current counts must
give the same answer on indistinguishable reachable cuts. -/
def Determines (cap : Capacity) (s : Room n) (lo hi : Point n) (bad : List (Point n))
    (readers : List (Fin n)) : Prop :=
  ∀ x y, At cap s lo hi x → At cap s lo hi y → (∀ i ∈ readers, x i = y i) →
    (Passes bad x ↔ Passes bad y)

variable {cap : Capacity} {s f : Room n} {ref : List Turn} {test : Point n → Bool}
  {lo hi : Point n} {t : RoleGuard.Plan n}

private theorem member_iff (reference : Run cap s ref f) (stop : Stopped cap f)
    (fits : Fits cap s.queues) (bound : Below hi (pos ref))
    (ok : check cap s test lo hi t = true) (i : Fin n) :
    i ∈ publishers cap s ref hi (RoleGuard.rows lo t) ↔
      ∃ r ∈ maxima (RoleGuard.rows lo t), At cap s lo hi (bump r i) := by
  simp only [publishers,List.mem_filter,List.mem_finRange,true_and,List.any_eq_true,
    Bool.and_eq_true_iff,decide_eq_true_eq]
  constructor
  · rintro ⟨r,mem,lt,admitted⟩
    obtain ⟨_,_,_,_,low,high⟩ := RoleGuard.realized ok mem
    have inside := under high lt
    obtain ⟨w,u,run,eq⟩ := (clipped reference stop fits
      (fun j => Nat.le_trans (inside j) (bound j))).mp admitted
    exact ⟨r,mem,w,u,run,eq,fun j => Nat.le_trans (low j) (forward i j),inside⟩
  · rintro ⟨r,mem,w,u,run,eq,_,high⟩
    have lt : r i < hi i := by
      have h := high i
      simp [bump] at h
      omega
    exact ⟨r,mem,lt,(clipped reference stop fits
      (fun j => Nat.le_trans (high j) (bound j))).mpr ⟨w,u,run,eq⟩⟩

/-- Omitted roles can be read as zero when the selected counts are current.
A later report from a different role can still suffice at an individual cut. -/
theorem enough (reference : Run cap s ref f) (stop : Stopped cap f)
    (fits : Fits cap s.queues) (bound : Below hi (pos ref))
    (ok : check cap s test lo hi t = true) {readers : List (Fin n)}
    (includeAll : publishers cap s ref hi (RoleGuard.rows lo t) ⊆ readers)
    {x} (now : At cap s lo hi x) :
    Passes (RoleGuard.rows lo t) x ↔ Passes (RoleGuard.rows lo t) (restrictTo readers x) := by
  rw [← Resize.Reports.passes_maxima,← Resize.Reports.passes_maxima (RoleGuard.rows lo t)
    (restrictTo readers x)]
  constructor
  · intro good r mem missed
    obtain ⟨i,lt,succ⟩ := escape (RoleGuard.realized ok mem) now (good r mem)
    have present := includeAll ((member_iff reference stop fits bound ok i).mpr ⟨r,mem,succ⟩)
    exact Nat.not_lt_of_ge (show x i ≤ r i by simpa [restrictTo,present] using missed i) lt
  · intro good r mem le
    apply good r mem
    intro j
    unfold restrictTo
    split
    · exact le j
    · exact Nat.zero_le _

/-- The listed publishers are the unique least determining set, even among
arbitrary functions of the selected participants' current counts. -/
theorem minimum (reference : Run cap s ref f) (stop : Stopped cap f)
    (fits : Fits cap s.queues) (bound : Below hi (pos ref))
    (ok : check cap s test lo hi t = true) (readers : List (Fin n)) :
    Determines cap s lo hi (RoleGuard.rows lo t) readers ↔
      publishers cap s ref hi (RoleGuard.rows lo t) ⊆ readers := by
  constructor
  · intro determines i mem
    obtain ⟨r,bad,next⟩ := (member_iff reference stop fits bound ok i).mp mem
    have separates : Passes (RoleGuard.rows lo t) (bump r i) := by
      apply (Resize.Reports.passes_maxima _ _).mp
      intro y hit le
      have eq := RoleGuard.incomparable _ r bad y hit (fun j => Nat.le_trans (forward i j) (le j))
      subst y
      have h := le i
      simp [bump] at h
      omega
    apply Classical.byContradiction
    intro missing
    have same : ∀ j ∈ readers, r j = bump r i j := by
      intro j obs
      have ne : j ≠ i := by rintro rfl; contradiction
      simp [bump,ne]
    have admitted := (determines r _ (RoleGuard.realized ok bad) next same).mpr separates
    exact (Resize.Reports.passes_maxima _ _).mpr admitted r bad (fun _ => Nat.le_refl _)
  · intro includeAll x y left right same
    have eq : restrictTo readers x = restrictTo readers y := by
      funext i
      by_cases h : i ∈ readers
      · simp [restrictTo,h,same i h]
      · simp [restrictTo,h]
    rw [enough reference stop fits bound ok includeAll left,
      enough reference stop fits bound ok includeAll right,eq]

end Koto.Link.Buffered.RolePublishers
