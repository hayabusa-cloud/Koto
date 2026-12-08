import Proof.ReportGuard

/-! All FIFO widths a host may choose after receiving a set of lower progress reports. -/
namespace Koto.Link.Buffered.Resize.Reports

open Koto.Lifetime.Causal (Below)

/-- Entry k records when k slots cease to be too few. The growth entry
    records when a larger width ceases to enable an otherwise blocked sender.
    A missing entry imposes no condition. A present empty clause never clears. -/
structure Monitor (n : Nat) where
  depths : List (Option (Clause n))
  growth : Option (Clause n)
  deriving DecidableEq, Repr

def Monitor.pending (entry : Option (Clause n)) (lower : Fin n → Nat) : Bool :=
  !permits entry.toList lower

private theorem pending_iff (entry : Option (Fin n → Nat)) {ceiling lower : Fin n → Nat}
    (credible : Below lower ceiling) :
    Monitor.pending (entry.map (sparse ceiling)) lower = true ↔
      ∃ row, entry = some row ∧ Below lower row := by
  cases entry with
  | none => simp [Monitor.pending,permits]
  | some row =>
    have crosses : permits [sparse ceiling row] lower = true ↔ ¬Below lower row := by
      simpa [Passes] using permits_sparse [row] credible
    change (!permits [sparse ceiling row] lower) = true ↔ _
    cases h : permits [sparse ceiling row] lower <;> simp_all

private def lastClause (cap : Capacity) (base ceiling : Fin n → Nat) (s : Room n)
    (h : List Turn) (test : Room n → Bool) :=
  (lastWhere cap base s h test).map (sparse ceiling)

private theorem lastClause_iff {cap} {s f : Room n} (run : Run cap s h f)
    (base ceiling lower : Fin n → Nat) (credible : Below lower ceiling) (test : Room n → Bool) :
    Monitor.pending (lastClause cap base ceiling s h test) lower = true ↔
      ∃ v, Compatible cap base lower s h v ∧ test v = true :=
  (pending_iff _ credible).trans (lastWhere_iff run base lower test)

/-- Allocate entries only up to the greatest observed depth. A large installed
    width on a quiet route adds no depth entries to the artifact. -/
def buildMonitor (cap : Capacity) (base ceiling : Fin n → Nat) (s : Room n) (h : List Turn)
    (a b : Fin n) : Monitor n :=
  let depth := (limits cap a b (visits cap s h)).minimum
  let entry := lastClause cap base ceiling s h
  ⟨(List.range depth).map (fun k => entry (fun v => decide (k < (v.queues (a,b)).length))),
    entry (fun v => waitingAt cap v a b)⟩

private def floorOf (rows : List (Option (Clause n) × Nat)) (lower : Fin n → Nat) : Nat :=
  rows.foldr (fun (entry,k) m => if Monitor.pending entry lower then max (k+1) m else m) 0

private theorem floor_le (rows : List (Option (Clause n) × Nat)) (lower : Fin n → Nat) (width : Nat) :
    floorOf rows lower ≤ width ↔ ∀ e k, (e,k) ∈ rows → Monitor.pending e lower = true → k < width := by
  induction rows with
  | nil => simp [floorOf]
  | cons p rows ih =>
    obtain ⟨e,k⟩ := p
    change (if Monitor.pending e lower then max (k+1) (floorOf rows lower) else floorOf rows lower) ≤ width ↔ _
    cases flag : Monitor.pending e lower <;> simp [ih,Nat.max_le] <;> grind

def Monitor.bounds (m : Monitor n) (lower : Fin n → Nat) : Bound :=
  ⟨floorOf m.depths.zipIdx lower, pending m.growth lower⟩

private theorem peak_le (cap : Capacity) (a b : Fin n) (states : List (Room n)) (k : Nat) :
    (limits cap a b states).minimum ≤ k ↔ ∀ v ∈ states, (v.queues (a,b)).length ≤ k := by
  induction states with
  | nil => simp [limits]
  | cons v vs ih => simp [limits,observe,Nat.max_le,ih]

theorem monitor_size {cap} {s f : Room n} (run : Run cap s h f) (fits : Fits cap s.queues)
    (base ceiling : Fin n → Nat) (a b : Fin n) :
    (buildMonitor cap base ceiling s h a b).depths.length = (limits cap a b (visits cap s h)).minimum ∧
    (buildMonitor cap base ceiling s h a b).depths.length ≤ cap (a,b) := by
  simp only [buildMonitor,List.length_map,List.length_range,true_and]
  apply (peak_le ..).mpr
  intro v mem
  obtain ⟨_,_,prefixRun⟩ := (visited run).mp mem
  exact run_fits prefixRun fits (a,b)

/-- Read a single route's interval directly against every compatible prefix. -/
theorem read_monitor {cap} {s f : Room n} (run : Run cap s h f)
    (base ceiling lower : Fin n → Nat) (credible : Below lower ceiling) (a b : Fin n) (width : Nat) :
    ((buildMonitor cap base ceiling s h a b).bounds lower).allows (cap (a,b)) width ↔
    ∀ v, Compatible cap base lower s h v → (v.queues (a,b)).length ≤ width ∧
      (Waiting cap v (a,b) → width ≤ cap (a,b)) := by
  let peak := (limits cap a b (visits cap s h)).minimum
  let depth (k : Nat) := lastClause cap base ceiling s h (fun v => decide (k < (v.queues (a,b)).length))
  have depth_iff (k : Nat) : Monitor.pending (depth k) lower = true ↔
      ∃ v, Compatible cap base lower s h v ∧ k < (v.queues (a,b)).length := by
    simpa [depth] using lastClause_iff run base ceiling lower credible (fun v => decide (k < (v.queues (a,b)).length))
  have pin := lastClause_iff run base ceiling lower credible (fun v => waitingAt cap v a b)
  simp only [waitingAt_iff] at pin
  change (floorOf ((List.range peak).map depth).zipIdx lower ≤ width ∧ _) ↔ _
  rw [floor_le]
  constructor
  · rintro ⟨fits,fixed⟩ v seen
    constructor
    · apply Nat.le_of_not_gt
      intro small
      have mem : v ∈ visits cap s h := by
        obtain ⟨z,pre,path,_⟩ := seen
        exact (visited run).mpr ⟨z,pre,path⟩
      have top := (peak_le cap a b (visits cap s h) peak).mp (Nat.le_refl _) v mem
      have inside := Nat.lt_of_lt_of_le small top
      exact (Nat.lt_irrefl width) (fits _ width
        (List.mk_mem_zipIdx_iff_getElem?.mpr (by simp [inside]))
        ((depth_iff width).mpr ⟨v,seen,small⟩))
    · intro block
      exact fixed (pin.mpr ⟨v,seen,block⟩)
  · intro safe
    constructor
    · intro e k mem pending
      have get := List.mk_mem_zipIdx_iff_getElem?.mp mem
      by_cases small : k < peak
      · simp [small] at get
        obtain ⟨v,seen,big⟩ := (depth_iff k).mp (get ▸ pending)
        exact Nat.lt_of_lt_of_le big (safe v seen).1
      · simp [small] at get
    · intro pending
      obtain ⟨v,seen,block⟩ := pin.mp pending
      exact (safe v seen).2 block

/-- Checking a particular width requires just its depth clause and, for an
    increase, the growth clause. The host can index the serialized depth array. -/
def Monitor.accepts (m : Monitor n) (lower : Fin n → Nat) (old width : Nat) : Bool :=
  !pending (m.depths[width]?.join) lower && (decide (width ≤ old) || !pending m.growth lower)

theorem accepts_iff {cap} {s f : Room n} (run : Run cap s h f)
    (base ceiling lower : Fin n → Nat) (credible : Below lower ceiling) (a b : Fin n) (width : Nat) :
    let m := buildMonitor cap base ceiling s h a b
    m.accepts lower (cap (a,b)) width = true ↔ (m.bounds lower).allows (cap (a,b)) width := by
  let peak := (limits cap a b (visits cap s h)).minimum
  let m := buildMonitor cap base ceiling s h a b
  have breach : Monitor.pending (m.depths[width]?.join) lower = true ↔
      ∃ v, Compatible cap base lower s h v ∧ width < (v.queues (a,b)).length := by
    by_cases inside : width < peak
    · have eq : m.depths[width]?.join =
          lastClause cap base ceiling s h (fun v => decide (width < (v.queues (a,b)).length)) := by
        have hit : (List.range peak)[width]? = some width := by simp [inside]
        change (((List.range peak).map _)[width]?).join = _
        simp [hit]
      rw [eq]
      simpa using lastClause_iff run base ceiling lower credible (fun v => decide (width < (v.queues (a,b)).length))
    · have noEntry : m.depths[width]? = none := by
        apply List.getElem?_eq_none
        simpa [m,buildMonitor,peak] using Nat.le_of_not_gt inside
      rw [noEntry]
      constructor
      · intro impossible; simp [Monitor.pending,permits] at impossible
      · rintro ⟨v,⟨z,pre,path,_⟩,big⟩
        have mem := (visited run).mpr (show Along cap s h v from ⟨z,pre,path⟩)
        exact False.elim (inside (Nat.lt_of_lt_of_le big ((peak_le cap a b _ peak).mp (Nat.le_refl _) v mem)))
  have pin : Monitor.pending m.growth lower = true ↔ ∃ v, Compatible cap base lower s h v ∧ Waiting cap v (a,b) := by
    simpa [m,buildMonitor,waitingAt_iff] using lastClause_iff run base ceiling lower credible (fun v => waitingAt cap v a b)
  change m.accepts lower (cap (a,b)) width = true ↔ _
  rw [read_monitor run base ceiling lower credible a b width]
  simp only [Monitor.accepts,Bool.and_eq_true,Bool.not_eq_true',Bool.or_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨fit,upper⟩ v seen
    refine ⟨Nat.le_of_not_gt (fun small => Bool.noConfusion (fit.symm.trans (breach.mpr ⟨v,seen,small⟩))),?_⟩
    intro waiting
    exact upper.elim id (fun no => False.elim (Bool.noConfusion (no.symm.trans (pin.mpr ⟨v,seen,waiting⟩))))
  · intro safe
    constructor
    · cases hit : Monitor.pending (m.depths[width]?.join) lower with
      | false => rfl
      | true =>
        obtain ⟨v,seen,big⟩ := breach.mp hit
        exact False.elim (Nat.not_lt_of_ge (safe v seen).1 big)
    · by_cases fits : width ≤ cap (a,b)
      · exact Or.inl fits
      · right
        cases hit : Monitor.pending m.growth lower with
        | false => rfl
        | true =>
          obtain ⟨v,seen,wait⟩ := pin.mp hit
          exact False.elim (fits ((safe v seen).2 wait))

/-- The artifact is independent of both the eventual reports and the proposed
    widths. Each route is tested against the same original installation. -/
theorem all_widths {old} {initial : Network n} {s : Room n}
    (reached : Run old ⟨initial,empty⟩ startWord s) (base ceiling lower : Fin n → Nat)
    (history : Fin n → List Turn) (ok : ∀ b : Fin n, checks old b s (history b) = true)
    (credible : Below lower ceiling) (next : Capacity) :
    Authorized old next s base lower ↔ ∀ a b : Fin n,
      ((buildMonitor old base ceiling s (history b) a b).bounds lower).allows (old (a,b)) (next (a,b)) := by
  let late (i : Fin n) := checked_schedule (ok i)
  rw [on_schedules reached base lower history late]
  constructor
  · intro safe a b
    obtain ⟨_,deferred⟩ := late b
    apply (read_monitor deferred.path base ceiling lower credible a b _).mpr
    intro v seen
    exact ⟨Nat.le_of_not_gt (fun small => safe b v seen ⟨a,Or.inl small⟩),
      fun block => Nat.le_of_not_gt (fun big => safe b v seen ⟨a,Or.inr ⟨big,block⟩⟩)⟩
  · rintro all b v seen ⟨a,bad⟩
    obtain ⟨_,deferred⟩ := late b
    have here := (read_monitor deferred.path base ceiling lower credible a b _).mp (all a b) v seen
    rcases bad with small | ⟨big,block⟩
    · exact Nat.not_lt_of_ge here.1 small
    · exact Nat.not_lt_of_ge (here.2 block) big

/-- A proposal that changes a single directed lane of the reference layout. -/
def onRoute (old : Capacity) (r : Route) (width : Nat) : Capacity :=
  fun q => if q = r then width else old q

theorem one_width {old} {initial : Network n} {s : Room n}
    (reached : Run old ⟨initial,empty⟩ startWord s) (base ceiling lower : Fin n → Nat)
    (history : Fin n → List Turn) (ok : ∀ i : Fin n, checks old i s (history i) = true)
    (credible : Below lower ceiling) (a b : Fin n) (width : Nat) :
    Authorized old (onRoute old (a,b) width) s base lower ↔
      ((buildMonitor old base ceiling s (history b) a b).bounds lower).allows (old (a,b)) width := by
  have fits := run_fits reached (fun _ => Nat.zero_le _)
  have self : Authorized old old s base lower := fun _ _ path _ =>
    ⟨run_fits path fits,fun _ => Iff.rfl,fun _ _ => Iff.rfl⟩
  have all := all_widths reached base ceiling lower history ok credible
  rw [all]
  constructor
  · intro h; simpa [onRoute] using h a b
  · intro permit i j
    by_cases eq : (i.val,j.val) = (a.val,b.val)
    · obtain rfl : i = a := Fin.ext (congrArg Prod.fst eq)
      obtain rfl : j = b := Fin.ext (congrArg Prod.snd eq)
      simpa [onRoute] using permit
    · simpa [onRoute,eq] using (all old).mp self i j

end Koto.Link.Buffered.Resize.Reports
