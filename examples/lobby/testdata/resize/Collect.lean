import Comparison

/-! Compiling reports gathered while bounded channels continue to run. -/
namespace Koto.Link.Buffered.Resize.Comparison
open Reports
open Koto.Lifetime.Causal (Below)
variable {n : Nat} {old : Capacity}

abbrev Mask (n : Nat) := Fin n → Bool

private theorem chain {x y z : Point n} (a : Below x y) (b : Below y z) : Below x z :=
  fun i => Nat.le_trans (a i) (b i)

private def meet (x y : Point n) : Point n := fun i => min (x i) (y i)

private theorem earlier {a w : List Turn} (pre : a.IsPrefix w) (base : Point n) :
    Below (positions base a) (positions base w) :=
  fun i => Nat.add_le_add_left (pre.filterMap (Turn.view i)).length_le _

private theorem split {s u : Room n} {w z} (path : Run old s (w ++ z) u) :
    ∃ v, Run old s w v ∧ Run old v z u := by
  induction w generalizing s with
  | nil => exact ⟨_,.nil,path⟩
  | cons a w ih =>
    cases path with
    | cons st rest =>
      obtain ⟨v,first,second⟩ := ih rest
      exact ⟨_,.cons st first,second⟩

private def overlay (m : Mask n) (y x : Point n) : Point n :=
  fun i => if m i then y i else x i

def keep (m : Mask n) (x : Point n) := overlay m x (fun _ => 0)

namespace Layout

def top (p : Layout n old) : Point n := fun i => positions p.base (p.history i) i

theorem bounded (p : Layout n old) {w u} (path : Run old p.room w u) :
    Below (positions p.base w) p.top := position_bound path _ _ p.checked

private theorem reference (p : Layout n old) :
    ∃ h f, Run old p.room h f ∧ Stopped old f := by
  cases n with
  | zero => exact ⟨[],_,.nil,stopped_of_no_turn (fun i => Fin.elim0 i)⟩
  | succ n =>
    obtain ⟨f,late⟩ := checked_schedule (p.checked 0)
    exact ⟨_,f,late.path,late.stopped⟩

private theorem unique_counts (p : Layout n old) {w z u}
    (r : Run old p.room w u) (s : Run old p.room z u) :
    positions p.base w = positions p.base z := by
  obtain ⟨_,_,ref,stop⟩ := p.reference
  exact same_positions r s ref stop _

/-- An earlier observation and a proposed finishing cut have a
common past containing every commitment that they both include. -/
theorem common_past (p : Layout n old) {x y}
    (a : p.Observed x) (b : p.Observed y) : p.Observed (meet x y) := by
  obtain ⟨w,u,left,rfl⟩ := a
  obtain ⟨z,v,right,rfl⟩ := b
  obtain ⟨_,_,ref,stop⟩ := p.reference
  obtain ⟨_,_,start⟩ := p.reached
  have fit := run_fits start (fun _ => Nat.zero_le _)
  let hi : Point n := fun i => max (RoleGuard.pos w i) (RoleGuard.pos z i)
  have both := LeastCut.meet (lo := fun _ => 0) (hi := hi) ref stop fit
    (x := RoleGuard.pos w) (y := RoleGuard.pos z)
    ⟨w,u,left,rfl,fun _ => Nat.zero_le _,fun _ => Nat.le_max_left ..⟩
    ⟨z,v,right,rfl,fun _ => Nat.zero_le _,fun _ => Nat.le_max_right ..⟩
  obtain ⟨t,_,run,counts,_⟩ := both
  refine ⟨_,_,run,funext fun i => ?_⟩
  have eq := congrFun counts i
  simp only [positions,meet,RoleGuard.pos] at eq ⊢
  omega

end Layout

/-- The host can see x on a run ending at u iff x belongs to the
domain and u is at least that far along. The explanatory run must
be a single legal interleaving, including when reads are delayed. -/
structure Collection (p : Layout n old) where
  reads : List Turn → Point n → Prop
  domain : Domain n
  bound : ∀ {x}, domain.admits x → Below x p.top
  exactAt : ∀ {w u x}, Run old p.room w u →
    ((∃ z, Run old p.room z u ∧ reads z x) ↔ domain.admits x ∧ Below x (positions p.base w))

namespace Collection
variable {p : Layout n old}

/-- Admitted reports retain the ordinary width contract, even when
the reported vector is impossible as an instantaneous snapshot. -/
theorem authorization (r : Collection p) {x} (ok : r.domain.admits x) (next : Capacity) :
    p.permits x next ↔ ∀ w u, Run old p.room w u → r.reads w x →
      Fits next u.queues ∧ SameBehavior old next u u := by
  constructor
  · intro yes w u path seen
    exact yes w u path ((r.exactAt path).mp ⟨_,path,seen⟩).2
  · intro safe w u path higher
    obtain ⟨_,run,seen⟩ := (r.exactAt path).mpr ⟨ok,higher⟩
    exact safe _ _ run seen

private theorem at_count {α β : Type} (f : α → Option β) (w : List α) (k : Nat)
    (bound : k ≤ (w.filterMap f).length) :
    ∃ t : List α, t.IsPrefix w ∧ (t.filterMap f).length = k := by
  induction w generalizing k with
  | nil => exact ⟨[],List.prefix_refl _,by simp at bound; simp [bound]⟩
  | cons a w ih =>
    cases k with
    | zero => exact ⟨[],List.nil_prefix,rfl⟩
    | succ k =>
      cases act : f a with
      | none =>
        obtain ⟨t,pre,eq⟩ := ih (k+1) (by simpa [act] using bound)
        exact ⟨a::t,List.cons_prefix_cons.mpr ⟨rfl,pre⟩,by simp [act,eq]⟩
      | some b =>
        obtain ⟨t,pre,eq⟩ := ih k (by simpa [act] using bound)
        exact ⟨a::t,List.cons_prefix_cons.mpr ⟨rfl,pre⟩,by simp [act,eq]⟩


/-- Every admitted report is physically possible. In particular,
even with no participants the empty run realizes the empty report. -/
theorem possible (r : Collection p) {x} (ok : r.domain.admits x) :
    ∃ w u, Run old p.room w u ∧ r.reads w x := by
  obtain ⟨h,f,ref,stop⟩ := p.reference
  have le : Below p.top (positions p.base h) := by
    intro i
    obtain ⟨u,run⟩ := checked_schedule (p.checked i)
    exact Nat.add_le_add_left (((prefix_iff ref stop _).mp ⟨u,run.path⟩).2.2 i).length_le _
  obtain ⟨w,run,read⟩ := (r.exactAt ref).mpr ⟨ok,chain (r.bound ok) le⟩
  exact ⟨_,_,run,read⟩

private def independent (p : Layout n old) (m : Mask n) : Domain n where
  admits x := ∀ i, if m i then p.base i ≤ x i ∧ x i ≤ p.top i else x i = 0
  best hi := if ∀ i, m i = true → p.base i ≤ hi i then
      some (fun i => if m i then min (hi i) (p.top i) else 0)
    else none
  sound := by
    intro hi y hit
    split at hit
    · next h =>
        cases hit
        constructor
        · intro i
          have le : p.base i ≤ p.top i := p.bounded .nil i
          by_cases b : m i = true
          · simp [b]
            have := h i b
            omega
          · simp [b]
        · intro i
          dsimp
          split
          · exact Nat.min_le_left ..
          · exact Nat.zero_le _
    · contradiction
  covers := by
    intro hi x ok le
    have valid (i) (b : m i = true) : p.base i ≤ hi i := by
      have k := ok i
      simp [b] at k
      exact Nat.le_trans k.1 (le i)
    refine ⟨_,ite_eq_left valid,fun i => ?_⟩
    have k := ok i
    by_cases b : m i = true
    · simp [b] at k
      rw [ite_eq_left b]
      have := le i
      omega
    · simp [b] at k
      simp [b,k]

/-- Each reporting role chooses its own sample time. Silence
supplies a lower bound of zero, even with a nonzero base. -/
def loose (p : Layout n old) (m : Mask n) : Collection p where
  domain := independent p m
  reads w x := ∀ i, if m i then
      ∃ a : List Turn, a.IsPrefix w ∧ positions p.base a i = x i
    else x i = 0
  bound := by
    intro x ok i
    have k := ok i
    split at k
    · exact k.2
    · exact k ▸ Nat.zero_le _
  exactAt := by
    intro w u x path
    constructor
    · rintro ⟨z,run,read⟩
      rw [p.unique_counts path run]
      constructor
      · intro i
        have k := read i
        by_cases b : m i = true
        · simp [b] at k
          obtain ⟨a,pre,eq⟩ := k
          rw [ite_eq_left b,← eq]
          exact ⟨Nat.le_add_right .., chain (earlier pre _) (p.bounded run) i⟩
        · simpa [b] using k
      · intro i
        have k := read i
        split at k
        · obtain ⟨a,pre,eq⟩ := k
          exact eq ▸ earlier pre p.base i
        · exact k ▸ Nat.zero_le _
    · rintro ⟨ok,le⟩
      refine ⟨_,path,fun i => ?_⟩
      have k := ok i
      by_cases b : m i = true
      · rw [ite_eq_left b] at k ⊢
        have bound := le i
        simp only [positions,localWord] at bound
        obtain ⟨t,pre,len⟩ := at_count (Turn.view i) w (x i - p.base i) (by omega)
        refine ⟨t,pre,?_⟩
        simp only [positions,localWord,len]
        omega
      · simpa [b] using k

private theorem between {x y : Point n} (m : Mask n) (le : Below x y) :
    Below x (overlay m y x) ∧ Below (overlay m y x) y := by
  constructor <;> intro i <;> unfold overlay <;> split <;> first | exact le i | exact Nat.le_refl _

/-- To bound a sequence of reads, first maximize its last cut.
Earlier reads have to fit below that cut and their own bounds. -/
private def extend (r : Collection p) (m : Mask n) : Domain n where
  admits z := ∃ y x, p.Observed y ∧ r.domain.admits x ∧ Below x y ∧ overlay m y x = z
  best hi := (p.snapshots.best (overlay m hi p.top)).bind fun y =>
    (r.domain.best (meet y hi)).map (overlay m y)
  sound := by
    intro hi z hit
    obtain ⟨y,hy,later⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨x,hx,rfl⟩ := Option.map_eq_some_iff.mp later
    obtain ⟨obs,byHi⟩ := p.snapshots.sound hy
    obtain ⟨ok,byBoth⟩ := r.domain.sound hx
    have left := fun i => Nat.le_trans (byBoth i) (Nat.min_le_left ..)
    refine ⟨⟨y,x,obs,ok,left,rfl⟩,fun i => ?_⟩
    by_cases b : m i = true
    · simpa [overlay,b] using byHi i
    · simpa [overlay,b] using Nat.le_trans (byBoth i) (Nat.min_le_right ..)
  covers := by
    rintro hi _ ⟨y,x,obs,ok,le,rfl⟩ limit
    have within : Below y (overlay m hi p.top) := by
      obtain ⟨_,_,path,rfl⟩ := obs
      intro i
      by_cases b : m i = true
      · simpa [overlay,b] using limit i
      · simpa [overlay,b] using p.bounded path i
    obtain ⟨z,hz,larger⟩ := p.snapshots.covers obs within
    have earlierBound : Below x (meet z hi) := fun i =>
      Nat.le_min.mpr ⟨chain le larger i,chain (between m le).1 limit i⟩
    obtain ⟨v,hv,bigger⟩ := r.domain.covers ok earlierBound
    refine ⟨overlay m z v,by simp [hz,hv],fun i => ?_⟩
    unfold overlay
    split
    · exact larger i
    · exact bigger i

/-- Take a joint sample of the selected roles after the previous
reads. Unselected roles keep their old reports. There is no bound
on the number of steps between reads or before the final decision. -/
def thenRead (r : Collection p) (m : Mask n) : Collection p where
  domain := extend r m
  reads w z := ∃ a b x, w = a ++ b ∧ r.reads a x ∧ overlay m (positions p.base a) x = z
  bound := by
    rintro _ ⟨_,x,⟨_,_,path,rfl⟩,_,le,rfl⟩
    exact chain (between m le).2 (p.bounded path)
  exactAt := by
    intro w u z path
    constructor
    · rintro ⟨_,run,a,b,x,rfl,seen,rfl⟩
      obtain ⟨_,first,_⟩ := split run
      obtain ⟨ok,le⟩ := (r.exactAt first).mp ⟨_,first,seen⟩
      rw [p.unique_counts path run]
      exact ⟨⟨_,x,⟨_,_,first,rfl⟩,ok,le,rfl⟩,chain (between m le).2 (earlier ⟨b,rfl⟩ _)⟩
    · rintro ⟨⟨y,x,obs,ok,le,rfl⟩,limit⟩
      obtain ⟨a,v,first,counts⟩ := p.common_past obs ⟨w,u,path,rfl⟩
      have before : Below x (positions p.base a) := by
        rw [counts]
        exact fun i => Nat.le_min.mpr ⟨le i,chain (between m le).1 limit i⟩
      obtain ⟨k,run,read⟩ := (r.exactAt first).mpr ⟨ok,before⟩
      obtain ⟨b,tail⟩ := p.extend_to first path (by rw [counts]; exact fun _ => Nat.min_le_right ..)
      refine ⟨_,run.append tail,k,b,x,rfl,read,?_⟩
      rw [p.unique_counts run first,counts]
      funext i
      by_cases h : m i = true
      · have bound : y i ≤ positions p.base w i := by simpa [overlay,h] using limit i
        simp [overlay,meet,h,Nat.min_eq_left bound]
      · simp [overlay,h]

/-- Starting without reports, take each listed group at one instant. -/
def ordered (p : Layout n old) (groups : List (Mask n)) : Collection p :=
  groups.foldl thenRead (loose p fun _ => false)

#koto_audit Layout.extend_to
#koto_audit Layout.common_past
#koto_audit possible
#koto_audit authorization

theorem generated (p : Layout n old) (initial : Mask n) (groups : List (Mask n))
    {w u x} (path : Run old p.room w u) :
    let r := groups.foldl thenRead (loose p initial)
    (∃ z, Run old p.room z u ∧ r.reads z x) ↔ r.domain.admits x ∧ Below x (positions p.base w) :=
  (groups.foldl thenRead (loose p initial)).exactAt path

#koto_audit generated

/-- Removing a role from a read removes the actual sample.
Both directions refer to the same execution word. -/
def restrict (m g : Mask n) : Mask n := fun i => m i && g i

def Projects (m : Mask n) (full small : Collection p) : Prop :=
  ∀ w y, small.reads w y ↔ ∃ x, full.reads w x ∧ keep m x = y

private theorem first (p : Layout n old) (m g : Mask n) :
    Projects m (loose p g) (loose p (restrict m g)) := by
  intro w y
  constructor
  · intro seen
    let x := overlay m y (overlay g p.base (fun _ => 0))
    refine ⟨x,fun i => ?_,funext fun i => ?_⟩
    · have claim := seen i
      by_cases sent : m i = true
      · simpa [loose,restrict,x,overlay,sent] using claim
      · by_cases asked : g i = true
        · rw [ite_eq_left asked]
          exact ⟨[],List.nil_prefix,by simp [positions,localWord,x,overlay,sent,asked]⟩
        · simp [x,overlay,asked,sent]
    · have claim := seen i
      by_cases sent : m i = true
      · simp [keep,overlay,x,sent]
      · simp [restrict,sent] at claim
        simp [keep,overlay,sent,claim]
  · rintro ⟨x,seen,rfl⟩ i
    by_cases sent : m i = true
    · simpa [loose,restrict,keep,overlay,sent] using seen i
    · simp [restrict,keep,overlay,sent]

private theorem advance {m : Mask n} {r s : Collection p}
    (pr : Projects m r s) (g : Mask n) :
    Projects m (r.thenRead g) (s.thenRead (restrict m g)) := by
  have swap (z x : Point n) :
      keep m (overlay g z x) = overlay (restrict m g) z (keep m x) := by
    funext i
    cases h : m i <;> simp [keep,overlay,restrict,h]
  intro w y
  constructor
  · rintro ⟨a,b,t,rfl,seen,rfl⟩
    obtain ⟨x,read,rfl⟩ := (pr a t).mp seen
    exact ⟨_,⟨a,b,x,rfl,read,rfl⟩,swap _ _⟩
  · rintro ⟨_,⟨a,b,x,rfl,read,rfl⟩,rfl⟩
    exact ⟨a,b,keep m x,rfl,(pr a _).mpr ⟨_,read,rfl⟩,(swap _ _).symm⟩

theorem erase (p : Layout n old) (m initial : Mask n) (groups : List (Mask n)) :
    Projects m (groups.foldl thenRead (loose p initial))
      ((groups.map (restrict m)).foldl thenRead (loose p (restrict m initial))) := by
  suffices h : ∀ r s : Collection p, Projects m r s →
      Projects m (groups.foldl thenRead r) ((groups.map (restrict m)).foldl thenRead s) from
    h _ _ (first p m initial)
  induction groups with
  | nil => exact fun _ _ h => h
  | cons g gs ih => exact fun _ _ h => ih _ _ (advance h g)

#koto_audit erase

end Collection

/-- A room version and the discipline under which it reports. -/
structure Source (n : Nat) (old : Capacity) where
  layout : Layout n old
  samples : Collection layout

namespace Source

/-- Project the last failure of each receiver into the actual
report domain before hiding any coordinates. -/
def risks (s : Source n old) (next : Capacity) :=
  let p := s.layout
  (receiverRows old next p.base p.room p.history).filterMap s.samples.domain.best

theorem local_iff (s : Source n old) (next : Capacity) {x}
    (ok : s.samples.domain.admits x) :
    s.layout.permits x next ↔ Passes (s.risks next) x := by
  obtain ⟨_,_,start⟩ := s.layout.reached
  rw [Layout.permits,authorization_iff start _ _ s.layout.history
    (fun i => checked_schedule (s.layout.checked i))]
  constructor
  · intro safe y mem
    obtain ⟨z,hz,hit⟩ := List.mem_filterMap.mp mem
    obtain ⟨b,_,row⟩ := List.mem_filterMap.mp hz
    exact fun le => safe b z row (chain le (s.samples.domain.sound hit).2)
  · intro pass b z row le
    obtain ⟨y,hit,larger⟩ := s.samples.domain.covers ok le
    exact pass y (List.mem_filterMap.mpr
      ⟨z,List.mem_filterMap.mpr ⟨b,List.mem_finRange _,row⟩,hit⟩) larger

theorem denied (s : Source n old) (next : Capacity) {y} (mem : y ∈ s.risks next) :
    s.samples.domain.admits y ∧ ¬s.layout.permits y next := by
  obtain ⟨_,_,hit⟩ := List.mem_filterMap.mp mem
  have ok := (s.samples.domain.sound hit).1
  exact ⟨ok,fun yes => (s.local_iff next ok).mp yes y mem fun _ => Nat.le_refl _⟩

/-- The greatest full report that can appear below a visible bound. -/
def best (s : Source n old) (m : Mask n) (z : Point n) :=
  s.samples.domain.best (overlay m z s.layout.top)

theorem best_iff (s : Source n old) (m : Mask n) (z : Point n) {x}
    (ok : s.samples.domain.admits x) :
    Below (keep m x) z ↔ Below x (overlay m z s.layout.top) := by
  constructor
  · intro le i
    by_cases h : m i = true
    · simpa [keep,overlay,h] using le i
    · simpa [overlay,h] using s.samples.bound ok i
  · intro le i
    by_cases h : m i = true
    · simpa [keep,overlay,h] using le i
    · simp [keep,overlay,h]

/-- Any smaller full report is denied if the greatest one is. -/
def blocked (s : Source n old) (next : Capacity) (m : Mask n) (z : Point n) :=
  (s.best m z).all fun y =>
    !(Reports.permits (RoleGuard.compile s.layout.top (s.risks next)) y)

theorem blocked_iff (s : Source n old) (next : Capacity) (m : Mask n) (z : Point n) :
    s.blocked next m z = true ↔
      ∀ x, s.samples.domain.admits x → s.layout.permits x next → ¬Below (keep m x) z := by
  unfold blocked best
  rw [Option.all_eq_true]
  constructor
  · intro deny x ok yes le
    obtain ⟨y,hit,higher⟩ := s.samples.domain.covers ok ((s.best_iff m z ok).mp le)
    have valid := (s.samples.domain.sound hit).1
    have pass := (s.local_iff next ok).mp yes
    have good := (RoleGuard.compile_iff (s.samples.bound valid) (s.risks next)).mpr
      (fun row mem small => pass _ mem (chain higher small))
    have := deny y hit
    simp [good] at this
  · intro deny y hit
    obtain ⟨ok,le⟩ := s.samples.domain.sound hit
    have bad := fun yes => deny y ok yes ((s.best_iff m z ok).mpr le)
    cases test : Reports.permits (RoleGuard.compile s.layout.top (s.risks next)) y with
    | false => rfl
    | true => exact (bad ((s.local_iff next ok).mpr
        ((RoleGuard.compile_iff (s.samples.bound ok) _).mp test))).elim

end Source

namespace Plan

def rows (rooms : List (Source n old)) (next : Capacity) (m : Mask n) :=
  (rooms.flatMap fun s => s.risks next).map (keep m)

def check (rooms : List (Source n old)) (next : Capacity) (m : Mask n) :=
  let bad := rows rooms next m
  rooms.all fun s => bad.all (s.blocked next m)

def Serves (rooms : List (Source n old)) (next : Capacity) (m : Mask n) (f : Point n → Prop) :=
  ∀ s ∈ rooms, ∀ x, s.samples.domain.admits x → (f (keep m x) ↔ s.layout.permits x next)

def Monotone (f : Point n → Prop) :=
  ∀ {x y}, Below x y → f x → f y

private theorem keep_mono {x y : Point n} (m : Mask n) (le : Below x y) :
    Below (keep m x) (keep m y) := by
  intro i
  by_cases h : m i = true
  · simpa [keep,overlay,h] using le i
  · simp [keep,overlay,h]

private theorem exact_guard {rooms : List (Source n old)} {next m} (ok : check rooms next m = true) :
    Serves rooms next m (Passes (rows rooms next m)) := by
  simp only [check,List.all_eq_true,Source.blocked_iff] at ok
  intro s mem x valid
  constructor
  · intro pass
    apply (s.local_iff next valid).mpr
    intro y bad le
    have row : keep m y ∈ rows rooms next m := List.mem_map.mpr
      ⟨y,List.mem_flatMap.mpr ⟨s,mem,bad⟩,rfl⟩
    exact pass _ row (keep_mono m le)
  · exact fun yes z hz => ok s mem z hz x valid yes

/-- A mask passes precisely when some monotone decision, with
neither a version tag nor hidden counts, preserves the full answer. -/
theorem check_iff (rooms : List (Source n old)) (next : Capacity) (m : Mask n) :
    check rooms next m = true ↔ ∃ f, Monotone f ∧ Serves rooms next m f := by
  constructor
  · intro ok
    exact ⟨_,fun le pass y hy above => pass y hy (chain le above),exact_guard ok⟩
  · rintro ⟨f,up,serves⟩
    simp only [check,List.all_eq_true,Source.blocked_iff]
    intro s mem z hz x valid yes le
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hz
    obtain ⟨t,ht,bad⟩ := List.mem_flatMap.mp hy
    obtain ⟨ok,no⟩ := t.denied next bad
    exact no ((serves t ht y ok).mp (up le ((serves s mem x valid).mpr yes)))

/-- Once a plan passes, the decision on an actual reduced report
is exact even when the omitted reads never take place. -/
theorem reduced {rooms : List (Source n old)} {next m} (ok : check rooms next m = true)
    {s} (mem : s ∈ rooms) {small} (pr : Collection.Projects m s.samples small)
    {z} (valid : small.domain.admits z) :
    Passes (rows rooms next m) z ↔ s.layout.permits z next := by
  constructor
  · intro pass
    apply (small.authorization valid next).mpr
    intro w u run seen
    obtain ⟨x,read,rfl⟩ := (pr w z).mp seen
    obtain ⟨real,le⟩ := (s.samples.exactAt run).mp ⟨_,run,read⟩
    exact (exact_guard ok s mem x real).mp pass _ _ run le
  · intro yes
    obtain ⟨w,_,run,seen⟩ := small.possible valid
    obtain ⟨x,read,rfl⟩ := (pr w z).mp seen
    have real := ((s.samples.exactAt run).mp ⟨_,run,read⟩).1
    apply (exact_guard ok s mem x real).mpr
    exact fun _ _ path le => yes _ _ path (chain (Collection.between m (fun _ => Nat.zero_le _)).2 le)

def tests (rooms : List (Source n old)) (next : Capacity) (m : Mask n) (hi : Point n) :=
  RoleGuard.compile (keep m hi) (rows rooms next m)

theorem visible {rooms : List (Source n old)} {next m hi c i k}
    (clause : c ∈ tests rooms next m hi) (probe : (i,k) ∈ c) : m i = true := by
  obtain ⟨row,_,rfl⟩ := List.mem_map.mp clause
  obtain ⟨j,_,hit⟩ := List.mem_filterMap.mp probe
  split at hit
  · rename_i lt
    cases hit
    cases h : m i
    · simp [keep,overlay,h] at lt
    · rfl
  · contradiction

theorem compiled {rooms : List (Source n old)} {next m} (ok : check rooms next m = true)
    {s} (mem : s ∈ rooms) {x hi} (valid : s.samples.domain.admits x) (le : Below x hi) :
    let cs := tests rooms next m hi
    let input := keep m x
    RoleGuard.execute input (RoleGuard.lower cs) = RoleGuard.direct input cs ∧
      ((RoleGuard.execute input (RoleGuard.lower cs)).1 = true ↔ s.layout.permits x next) := by
  have upper := keep_mono m le
  refine ⟨RoleGuard.zero_overhead ..,?_⟩
  rw [RoleGuard.zero_overhead,RoleGuard.direct_value,tests,RoleGuard.compile_iff upper]
  exact exact_guard ok s mem x valid

/-- Choose senders before the request is known. There is no
enumeration of joint capacity vectors. -/
def uniform (rooms : List (Source n old)) (m : Mask n) : Bool :=
  (List.finRange n).all fun a =>
    (List.finRange n).all fun b =>
      (List.finRange (old (a,b) + 2)).all fun k =>
        check rooms (onRoute old (a,b) k) m

theorem uniform_iff (rooms : List (Source n old)) (m : Mask n) :
    uniform rooms m = true ↔ ∀ next, check rooms next m = true := by
  simp only [uniform,List.all_eq_true,List.mem_finRange,true_implies]
  refine ⟨?_,fun all _ _ _ => all _⟩
  intro all next
  apply (check_iff ..).mpr
  let lane := fun a b : Fin n => onRoute old (a,b) (index old a b (next (a,b)))
  refine ⟨fun y => ∀ a b, Passes (rows rooms (lane a b) m) y,?_,?_⟩
  · exact fun le h a b z bad small => h a b z bad (chain le small)
  · intro s mem x valid
    rw [Layout.byLane]
    exact forall_congr' fun a => forall_congr' fun b =>
      exact_guard (all a b _) s mem x valid

#koto_audit uniform_iff

#koto_audit Source.local_iff
#koto_audit check_iff
#koto_audit reduced
#koto_audit visible
#koto_audit compiled
end Plan
end Koto.Link.Buffered.Resize.Comparison
