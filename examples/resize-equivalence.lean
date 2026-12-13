import Proof.Audit

/-! A finite comparison of all decisions about live FIFO widths.
The two rooms may have different programs and different schedules.
A disagreement needs just one proposed lane and one lower report. -/
namespace Koto.Link.Buffered.Resize.Comparison
open Reports
open Koto.Lifetime.Causal (Below)

abbrev Point (n : Nat) := Fin n → Nat

/-- Data already checked by the resize monitor. -/
structure Layout (n : Nat) (old : Capacity) where
  room : Room n
  base : Point n
  history : Fin n → List Turn
  reached : ∃ initial w, Run old ⟨initial,empty⟩ w room
  checked : ∀ b : Fin n, checks old b room (history b) = true

variable {n : Nat} {old : Capacity}

private theorem trans {x y z : Point n} (a : Below x y) (b : Below y z) :
    Below x z := fun i => Nat.le_trans (a i) (b i)

private theorem unique {x y : Point n} (a : Below x y) (b : Below y x) :
    x = y := funext fun i => Nat.le_antisymm (a i) (b i)

private def mass (x : Point n) := ((List.finRange n).map x).sum

private theorem increase {x y : Point n} (le : Below x y) :
    mass x ≤ mass y ∧ (mass x = mass y → x = y) := by
  have aux (l : List (Fin n)) :
      (l.map x).sum ≤ (l.map y).sum ∧
      ((l.map x).sum = (l.map y).sum → ∀ i ∈ l, x i = y i) := by
    induction l with
    | nil => simp
    | cons j l ih =>
      simp only [List.map_cons,List.sum_cons]
      have := le j
      constructor
      · omega
      intro eq i mem
      rcases List.mem_cons.mp mem with rfl | tail
      · omega
      · exact ih.2 (by omega) i tail
  exact ⟨(aux _).1,fun eq => funext fun i => (aux _).2 eq i (List.mem_finRange i)⟩

/-- A domain admits a greatest report below each bound it can meet. -/
structure Domain (n : Nat) where
  admits : Point n → Prop
  best : Point n → Option (Point n)
  sound : ∀ {hi y}, best hi = some y → admits y ∧ Below y hi
  covers : ∀ {hi x}, admits x → Below x hi → ∃ y, best hi = some y ∧ Below x y

namespace Domain

theorem member (d : Domain n) (x : Point n) : d.admits x ↔ d.best x = some x := by
  constructor
  · intro h
    obtain ⟨y,hit,le⟩ := d.covers h (fun _ => Nat.le_refl _ : Below x x)
    rw [hit,unique (d.sound hit).2 le]
  · exact fun hit => (d.sound hit).1

/-- Project alternately. A pass that changes the bound removes at
least one turn. Every common candidate stays below both projections. -/
private def descend (d e : Domain n) : Nat → Point n → Option (Point n)
  | 0, _ => none
  | fuel+1, hi => do
    let x ← d.best hi
    let y ← e.best x
    if ∀ i, hi i ≤ y i then some y else descend d e fuel y

private theorem descent (d e : Domain n) (fuel : Nat) (hi : Point n) (enough : mass hi < fuel) :
    (∀ {z}, descend d e fuel hi = some z → (d.admits z ∧ e.admits z) ∧ Below z hi) ∧
    (∀ {z}, d.admits z → e.admits z → Below z hi →
      ∃ v, descend d e fuel hi = some v ∧ Below z v) := by
  induction fuel generalizing hi with
  | zero => omega
  | succ fuel ih =>
    cases hx : d.best hi with
    | none =>
      refine ⟨by simp [descend,hx],?_⟩
      intro z zd _ le
      obtain ⟨_,hit,_⟩ := d.covers zd le
      simp [hx] at hit
    | some x =>
      obtain ⟨xd,xh⟩ := d.sound hx
      have first {z} (zd : d.admits z) (le : Below z hi) : Below z x := by
        obtain ⟨v,hit,h⟩ := d.covers zd le
        cases hx.symm.trans hit
        exact h
      cases hy : e.best x with
      | none =>
        refine ⟨by simp [descend,hx,hy],?_⟩
        intro z zd ze le
        obtain ⟨_,hit,_⟩ := e.covers ze (first zd le)
        simp [hy] at hit
      | some y =>
        obtain ⟨ye,yx⟩ := e.sound hy
        have yh := trans yx xh
        by_cases stop : ∀ i, hi i ≤ y i
        · have xy := unique (trans xh stop) yx
          have done : descend d e (fuel+1) hi = some y := by simp [descend,hx,hy,stop]
          rw [done]
          refine ⟨?_,fun _ _ le => ⟨_,rfl,trans le stop⟩⟩
          intro z hit
          cases hit
          exact ⟨⟨xy ▸ xd,ye⟩,yh⟩
        · obtain ⟨le,strict⟩ := increase yh
          have ne : y ≠ hi := fun h => stop (by rw [h]; exact fun _ => Nat.le_refl _)
          have smaller := ih y (by have := mt strict ne; omega)
          have again : descend d e (fuel+1) hi = descend d e fuel y := by
            simp [descend,hx,hy,stop]
          rw [again]
          refine ⟨fun hit => ⟨(smaller.1 hit).1,trans (smaller.1 hit).2 yh⟩,?_⟩
          intro z zd ze bound
          obtain ⟨v,hit,h⟩ := e.covers ze (first zd bound)
          cases hy.symm.trans hit
          exact smaller.2 zd ze h

def inter (d e : Domain n) : Domain n where
  admits x := d.admits x ∧ e.admits x
  best hi := descend d e (mass hi + 1) hi
  sound := (descent d e _ _ (Nat.lt_succ_self _)).1
  covers h := (descent d e _ _ (Nat.lt_succ_self _)).2 h.1 h.2

end Domain

namespace Layout
open RoleGuard (pos full greatest step_of_ready)

/-- Choose any enabled actor with remaining budget. -/
private def pick (p : Layout n old) (hi : Point n) (w : List Turn) :=
  let u := after old p.room w
  (List.finRange n).find? fun i => ready old u i && decide (pos w i < hi i)

private def walk (p : Layout n old) (hi : Point n) : Nat → List Turn → List Turn
  | 0, w => w
  | fuel+1, w =>
    match p.pick hi w with
    | none => w
    | some i =>
      let u := after old p.room w
      match proposed i (u.roles i) u.queues with
      | none => w
      | some e => walk p hi fuel (w ++ [e])

private theorem filled (p : Layout n old) (hi : Point n) (fuel : Nat) {w u}
    (path : Run old p.room w u) (bound : Below (pos w) hi)
    (enough : mass hi < mass (pos (n := n) w) + fuel) :
    full old p.room hi (p.walk hi fuel w) = true := by
  induction fuel generalizing w u with
  | zero => have := (increase bound).1; omega
  | succ fuel ih =>
    have ok := (accepts_iff p.room w).mpr ⟨u,path⟩
    cases choice : p.pick hi w with
    | none =>
      simp only [walk,choice]
      refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨ok,?_⟩,List.all_eq_true.mpr ?_⟩
      · change ((List.finRange n).all fun i => decide (pos w i ≤ hi i)) = true
        exact List.all_eq_true.mpr fun i _ => decide_eq_true (bound i)
      intro i mem
      have no := List.find?_eq_none.mp choice i mem
      cases active : ready old (after old p.room w) i with
      | false => rfl
      | true =>
        simp [active] at no
        simp [Nat.le_antisymm (bound i) no]
    | some i =>
      have chosen := List.find?_some choice
      obtain ⟨active,lt⟩ := Bool.and_eq_true_iff.mp chosen
      have room : pos w i < hi i := of_decide_eq_true lt
      obtain ⟨e,t,step,actor⟩ := step_of_ready active
      have move : proposed i ((after old p.room w).roles i) (after old p.room w).queues = some e := by
        have turn := step.proposed_turn
        have eq : (⟨e.actor,e.actor_lt step.legal⟩ : Fin n) = i := Fin.ext actor
        simpa only [eq,actor] using turn
      have more : Run old p.room (w ++ [e]) t := (checked_run ok).append (.cons step .nil)
      have inc (j : Fin n) : pos (w ++ [e]) j = pos w j + if j = i then 1 else 0 := by
        by_cases eq : j = i
        · subst j; simp [pos,localWord,Turn.view,actor]
        · have ne : j.val ≠ i.val := fun h => eq (Fin.ext h)
          simp [pos,localWord,Turn.view,actor,eq,ne]
      have next : Below (pos (w ++ [e])) hi := by
        intro j
        rw [inc]
        by_cases eq : j = i
        · subst j; simpa using Nat.succ_le_of_lt room
        · simpa [eq] using bound j
      have rise : Below (Lane := Fin n) (pos w) (pos (w ++ [e])) :=
        fun j => by rw [inc]; exact Nat.le_add_right ..
      obtain ⟨le,strict⟩ := increase rise
      have ne : mass (pos (n := n) w) ≠ mass (pos (n := n) (w ++ [e])) := by
        intro same
        have bad := congrFun (strict same) i
        rw [inc] at bad
        simp at bad
      simp only [walk,choice,move]
      exact ih more next (by omega)

private def capped (p : Layout n old) (hi : Point n) :=
  p.walk hi (mass hi + 1) []

private theorem capped_full (p : Layout n old) (hi : Point n) :
    full old p.room hi (p.capped hi) = true :=
  p.filled hi _ .nil (fun _ => Nat.zero_le _) (by omega)

/-- One snapshot includes every role at a single reachable cut.
It can serve as a lower bound after play continues. -/
def Observed (p : Layout n old) (x : Point n) : Prop :=
  ∃ w u, Run old p.room w u ∧ positions p.base w = x

private def budget (p : Layout n old) (hi : Point n) : Point n :=
  fun i => hi i - p.base i

def snapshots (p : Layout n old) : Domain n where
  admits := p.Observed
  best hi := if ∀ i, p.base i ≤ hi i then
    some (positions p.base (p.capped (p.budget hi))) else none
  sound := by
    intro hi y hit
    split at hit
    · rename_i base
      cases hit
      obtain ⟨path,le,_⟩ := greatest (p.capped_full (p.budget hi))
      refine ⟨⟨_,_,path,rfl⟩,?_⟩
      intro i
      have := le i
      change p.base i + pos _ i ≤ hi i
      unfold budget at this ⊢
      specialize base i
      omega
    · contradiction
  covers := by
    rintro hi _ ⟨w,u,path,rfl⟩ le
    have within (i) : p.base i + pos w i ≤ hi i := le i
    have base (i) : p.base i ≤ hi i := Nat.le_trans (Nat.le_add_right ..) (within i)
    obtain ⟨_,_,top⟩ := greatest (p.capped_full (p.budget hi))
    have bound : Below (pos w) (p.budget hi) := by
      intro i
      unfold budget
      have := within i
      omega
    exact ⟨_,by simp [base]; rfl,fun i => Nat.add_le_add_left (top path bound i) _⟩

end Layout

/-- Use a common ceiling for credible reports, or none for all queries. -/
def Within (ceiling : Option (Point n)) (lower : Point n) :=
  ∀ c, ceiling = some c → Below lower c

private def clip (ceiling : Option (Point n)) (row : Point n) : Point n :=
  match ceiling with
  | none => row
  | some c => fun i => min (row i) (c i)

private theorem within_clip (ceiling : Option (Point n)) (row : Point n) :
    Within ceiling (clip ceiling row) := by
  rintro c rfl i
  exact Nat.min_le_right ..

private theorem clipped {ceiling : Option (Point n)} {lower : Point n}
    (ok : Within ceiling lower) (row : Point n) :
    Below lower (clip ceiling row) ↔ Below lower row := by
  cases ceiling with
  | none => rfl
  | some c =>
    exact ⟨fun h i => Nat.le_trans (h i) (Nat.min_le_left ..),
      fun h i => Nat.le_min.mpr ⟨h i,ok c rfl i⟩⟩

def window (ceiling : Option (Point n)) : Domain n where
  admits := Within ceiling
  best hi := some (clip ceiling hi)
  sound := by
    intro hi y hit
    cases hit
    have ok := within_clip ceiling hi
    exact ⟨ok,(clipped ok hi).mp (fun _ => Nat.le_refl _)⟩
  covers ok le := ⟨_,rfl,(clipped ok _).mpr le⟩

abbrev Width (old : Capacity) (a b : Fin n) := Fin (old (a,b) + 2)

def index (old : Capacity) (a b : Fin n) (w : Nat) : Width old a b :=
  ⟨min w (old (a,b)+1), by omega⟩

def Layout.permits (p : Layout n old) (lower : Point n) (next : Capacity) :=
  Authorized old next p.room p.base lower

/-- Two reachable cuts ordered by their counts can occur in one run. -/
theorem Layout.extend_to (p : Layout n old) {w u h v}
    (sample : Run old p.room w u) (path : Run old p.room h v)
    (higher : Below (positions p.base w) (positions p.base h)) :
    ∃ t, Run old u t v := by
  let limits := (List.finRange n).map fun i => (i.val,RoleGuard.pos h i)
  have attained : ∀ b ∈ limits, Concurrent.Observer.count (Turn.view b.1) h ≤ b.2 := by
    intro b mem
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp mem
    exact Nat.le_refl _
  have fullAt : ∀ e t, Step old v e t → ∃ b ∈ limits,
      Concurrent.Observer.count (Turn.view b.1) h = b.2 ∧ (e.view b.1).isSome = true := by
    intro e t st
    let i : Fin n := ⟨e.actor,e.actor_lt st.legal⟩
    exact ⟨(i.val,RoleGuard.pos h i),List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩,rfl,
      by simp [Turn.view,i]⟩
  have within : ∀ b ∈ limits, Concurrent.Observer.count (Turn.view b.1) w ≤ b.2 := by
    intro b mem
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp mem
    exact Nat.le_of_add_le_add_left (higher i)
  obtain ⟨t,tail,_⟩ :=
    Concurrent.Observer.bounded_complete (commutes old n) limits path attained fullAt sample within
  exact ⟨t,tail⟩

/-- Once a snapshot is known to have occurred, the compatible
rooms are precisely the continuations of the sampled room. -/
theorem Layout.later (p : Layout n old) {w u} (sample : Run old p.room w u) (next : Capacity) :
    p.permits (positions p.base w) next ↔ ∀ z v, Run old u z v →
      Fits next v.queues ∧ SameBehavior old next v v := by
  constructor
  · intro yes z v tail
    apply yes _ _ (sample.append tail)
    intro i
    simp [positions,localWord,List.filterMap_append]
  intro safe h v path higher
  obtain ⟨_,tail⟩ := p.extend_to sample path higher
  exact safe _ _ tail

def Layout.table (p : Layout n old) (d : Domain n)
    (a b : Fin n) (k : Width old a b) : Option (Point n) :=
  (lastRisk old (onRoute old (a,b) k) p.base b p.room (p.history b)).bind d.best

def Reject (row : Option (Point n)) (lower : Point n) : Prop :=
  ∃ x, row = some x ∧ Below lower x

private theorem one (p : Layout n old) {d : Domain n} {lower}
    (ok : d.admits lower) (a b : Fin n) (k : Width old a b) :
    p.permits lower (onRoute old (a,b) k) ↔ ¬Reject (p.table d a b k) lower := by
  obtain ⟨_,_,anchor⟩ := p.reached
  have late (i) := checked_schedule (p.checked i)
  let next := onRoute old (a,b) k
  have iff := authorization_iff (next := next) anchor p.base lower p.history late
  constructor
  · rintro yes ⟨row,hit,seen⟩
    obtain ⟨x,hx,chosen⟩ := Option.bind_eq_some_iff.mp hit
    exact iff.mp yes b x hx (trans seen (d.sound chosen).2)
  · intro clear
    apply iff.mpr
    intro j x hx seen
    by_cases eq : j = b
    · subst j
      obtain ⟨y,hit,le⟩ := d.covers ok seen
      exact clear ⟨y,Option.bind_eq_some_iff.mpr ⟨x,hx,hit⟩,le⟩
    obtain ⟨_,sched⟩ := late j
    obtain ⟨v,⟨_,_,path,_⟩,risk⟩ :=
      (lastWhere_iff sched.path p.base lower (fun v => atRisk old next v j)).mp ⟨x,hx,seen⟩
    obtain ⟨i,bad⟩ := atRisk_iff.mp risk
    have same : next (i,j) = old (i,j) := by
      have h : j.val ≠ b.val := fun e => eq (Fin.ext e)
      simp [next,onRoute,h]
    have fit := run_fits path (run_fits anchor (fun _ => Nat.zero_le _)) (i,j)
    rw [same] at bad
    exact bad.elim (Nat.not_lt_of_ge fit) (fun h => Nat.lt_irrefl _ h.1)

/-- Look up just the requested width. Every enlargement has the
same effect on blocked sends, so one growth entry suffices. -/
theorem lookup (p : Layout n old) {d : Domain n} {lower}
    (ok : d.admits lower) (next : Capacity) :
    p.permits lower next ↔ ∀ a b : Fin n,
      ¬Reject (p.table d a b (index old a b (next (a,b)))) lower := by
  obtain ⟨_,_,anchor⟩ := p.reached
  have top : Below lower lower := fun _ => Nat.le_refl _
  rw [Layout.permits,all_widths anchor p.base lower lower p.history p.checked top]
  refine forall_congr' (fun a => forall_congr' (fun b => ?_))
  rw [← one p ok,Layout.permits,one_width anchor p.base lower lower p.history p.checked top]
  have fit := run_fits anchor (fun _ => Nat.zero_le _)
  have self : p.permits lower old := fun _ _ path _ =>
    ⟨run_fits path fit,fun _ => Iff.rfl,fun _ _ => Iff.rfl⟩
  have bound := (all_widths anchor p.base lower lower p.history p.checked top old).mp self a b
  have enough := bound.1
  by_cases small : next (a,b) ≤ old (a,b) + 1
  · simp [index,Nat.min_eq_left small]
  · simp only [index,Nat.min_eq_right (Nat.le_of_not_ge small),Bound.allows]
    constructor
    · exact fun h => ⟨by omega,fun pinned => by have := h.2 pinned; omega⟩
    · exact fun h => ⟨by omega,fun pinned => by have := h.2 pinned; omega⟩

/-- A request with many changed lanes is equivalent to its
individual changes. One representative covers all larger widths. -/
theorem Layout.byLane (p : Layout n old) (x : Point n) (next : Capacity) :
    p.permits x next ↔ ∀ a b : Fin n,
      p.permits x (onRoute old (a,b) (index old a b (next (a,b)))) := by
  have ok : (window none).admits x := fun _ impossible => nomatch impossible
  rw [lookup p ok]
  exact forall_congr' fun a => forall_congr' fun b => (one p ok a b _).symm

#koto_audit Layout.byLane

private def exclusive : Option (Point n) → Option (Point n) → Option (Point n)
  | none, _ => none
  | some x, none => some x
  | some x, some y => if ∀ i, x i ≤ y i then none else some x

/-- Test only the recorded last reports. One must distinguish any
different pair of downward closed sets having single maxima. -/
def distinguish (r s : Option (Point n)) := exclusive r s <|> exclusive s r

theorem same {r s : Option (Point n)} : distinguish r s = none ↔ r = s := by
  cases r with
  | none => cases s <;> simp [distinguish,exclusive]
  | some x =>
    cases s with
    | none => simp [distinguish,exclusive]
    | some y =>
      by_cases xy : ∀ i, x i ≤ y i
      · by_cases yx : ∀ i, y i ≤ x i
        · have eq : x = y := funext (fun i => Nat.le_antisymm (xy i) (yx i))
          subst y; simp [distinguish,exclusive]
        · have ne : x ≠ y := fun e => yx (by rw [e]; exact fun _ => Nat.le_refl _)
          simp [distinguish,exclusive,xy,yx,ne]
      · have ne : x ≠ y := fun e => xy (by rw [e]; exact fun _ => Nat.le_refl _)
        simp [distinguish,exclusive,xy,ne]

private theorem alone {r s : Option (Point n)} {x}
    (hit : exclusive r s = some x) : r = some x ∧ ¬Reject s x := by
  cases r with
  | none => contradiction
  | some a =>
    cases s with
    | none => simp [exclusive] at hit; simp [hit,Reject]
    | some b =>
      by_cases h : ∀ i, a i ≤ b i
      · simp [exclusive,h] at hit
      · have eq : a = x := by simpa [exclusive,h] using hit
        subst x
        simpa [Reject] using (show ¬Below a b from h)

private theorem differs {r s : Option (Point n)} {x} (hit : distinguish r s = some x) :
    (r = some x ∧ ¬Reject s x) ∨ (s = some x ∧ ¬Reject r x) := by
  unfold distinguish at hit
  cases h : exclusive r s with
  | none => exact Or.inr (alone (by simpa [h] using hit))
  | some y =>
    have eq : y = x := by simpa [h] using hit
    exact Or.inl (alone (eq ▸ h))

structure Probe (n : Nat) where
  lane : Route
  width : Nat
  lower : Point n

def compare (p q : Layout n old) (d : Domain n) : Option (Probe n) :=
  (List.finRange n).findSome? fun (a : Fin n) =>
    (List.finRange n).findSome? fun (b : Fin n) =>
      (List.finRange (old (a,b) + 2)).findSome? fun k =>
        (distinguish (p.table d a b k) (q.table d a b k)).map
          fun lower => ⟨(a,b),k,lower⟩

theorem compare_none {p q : Layout n old} {d : Domain n} :
    compare p q d = none ↔ p.table d = q.table d := by
  simp [compare,List.findSome?_eq_none_iff,same,funext_iff]

private theorem credible {p : Layout n old} {c : Domain n}
    {a b k x} (hit : p.table c a b k = some x) : c.admits x := by
  obtain ⟨_,_,chosen⟩ := Option.bind_eq_some_iff.mp hit
  exact (c.sound chosen).1

/-- Every returned witness is a valid report and a change to one
route on which the answers disagree. -/
theorem counterexample {p q : Layout n old} {c w} (hit : compare p q c = some w) :
    c.admits w.lower ∧
    ¬(p.permits w.lower (onRoute old w.lane w.width) ↔
      q.permits w.lower (onRoute old w.lane w.width)) := by
  obtain ⟨a,_,ha⟩ := List.exists_of_findSome?_eq_some hit
  obtain ⟨b,_,hb⟩ := List.exists_of_findSome?_eq_some ha
  obtain ⟨k,_,hk⟩ := List.exists_of_findSome?_eq_some hb
  obtain ⟨x,hx,rfl⟩ := Option.map_eq_some_iff.mp hk
  have diff := differs hx
  have ok : c.admits x := diff.elim (fun h => credible h.1) (fun h => credible h.1)
  refine ⟨ok,?_⟩
  change ¬(p.permits x (onRoute old (a,b) k) ↔ q.permits x (onRoute old (a,b) k))
  rw [one p ok a b k, one q ok a b k]
  intro agree
  rcases diff with ⟨left,right⟩|⟨right,left⟩
  · exact agree.mpr right ⟨x,left,fun _ => Nat.le_refl _⟩
  · exact agree.mp left ⟨x,right,fun _ => Nat.le_refl _⟩

/-- The table is a complete invariant of every width decision in
the supplied domain, even across different endpoint shapes. -/
theorem complete (p q : Layout n old) (c : Domain n) :
    p.table c = q.table c ↔
      ∀ lower, c.admits lower → ∀ next, (p.permits lower next ↔ q.permits lower next) := by
  constructor
  · intro eq lower ok next
    rw [lookup p ok,lookup q ok,eq]
  · intro agree
    apply compare_none.mp
    cases h : compare p q c with
    | none => rfl
    | some w =>
      have bad := counterexample h
      exact (bad.2 (agree w.lower bad.1 _)).elim

#koto_audit lookup
#koto_audit compare_none
#koto_audit counterexample
#koto_audit complete

/-- The host sees a report and a proposed capacity, without a room tag. -/
abbrev Decision (n : Nat) := Point n → Capacity → Prop

def Layout.servedBy (p : Layout n old) (f : Decision n) :=
  ∀ x, p.Observed x → ∀ next, f x next ↔ p.permits x next

def common (p q : Layout n old) := p.snapshots.inter q.snapshots

/-- Agreement is necessary only on the overlap. A decision can
select the first room that could have produced the snapshot. -/
theorem sharing (p q : Layout n old) :
    compare p q (common p q) = none ↔ ∃ f, p.servedBy f ∧ q.servedBy f := by
  rw [compare_none,complete]
  constructor
  · intro agree
    refine ⟨fun x next => (p.Observed x ∧ p.permits x next) ∨
      (q.Observed x ∧ q.permits x next),?_,?_⟩
    · intro x hp next
      exact ⟨fun h => h.elim And.right (fun z => (agree x ⟨hp,z.1⟩ next).mpr z.2),
        fun h => Or.inl ⟨hp,h⟩⟩
    · intro x hq next
      exact ⟨fun h => h.elim (fun z => (agree x ⟨z.1,hq⟩ next).mp z.2) And.right,
        fun h => Or.inr ⟨hq,h⟩⟩
  · rintro ⟨f,hp,hq⟩ x ⟨xp,xq⟩ next
    exact (hp x xp next).symm.trans (hq x xq next)

/-- A catalog may assign the same tag to any group with no
disagreeing pair. Taking the transitive closure would be unsound. -/
theorem tags {I Tag : Type} (plan : I → Layout n old) (tag : I → Tag) :
    (∀ i j, tag i = tag j → compare (plan i) (plan j) (common (plan i) (plan j)) = none) ↔
      ∃ f : Tag → Decision n, ∀ i, (plan i).servedBy (f (tag i)) := by
  constructor
  · intro check
    refine ⟨fun t x next => ∃ j, tag j = t ∧ (plan j).Observed x ∧ (plan j).permits x next,?_⟩
    intro i x seen next
    refine ⟨?_,fun yes => ⟨i,rfl,seen,yes⟩⟩
    rintro ⟨j,eq,other,yes⟩
    have agree := (complete _ _ _).mp (compare_none.mp (check j i eq))
    exact (agree x ⟨other,seen⟩ next).mp yes
  · rintro ⟨f,all⟩ i j eq
    exact (sharing ..).mpr ⟨_,all i,eq.symm ▸ all j⟩

/-- Prepare one finite catalog per proposal. The host receives the
counts alone. It denies reports that no member could have produced. -/
def decoder (catalog : List (Layout n old)) (next : Capacity) : Point n → Bool :=
  let prepared := catalog.map fun p =>
    let hi := fun i => positions p.base (p.history i) i
    (p.snapshots,guard old next p.base hi p.room p.history)
  fun x => prepared.any fun (d,tests) =>
    (d.best x).any (fun y => decide (∀ i, y i = x i)) && Reports.permits tests x

theorem decoded (catalog : List (Layout n old)) (next : Capacity) (x : Point n) :
    decoder catalog next x = true ↔
      ∃ p ∈ catalog, p.Observed x ∧ p.permits x next := by
  have recognizes (d : Domain n) :
      (d.best x).any (fun y => decide (∀ i, y i = x i)) = true ↔ d.admits x := by
    rw [d.member]
    cases d.best x <;> simp [funext_iff]
  simp only [decoder,List.any_map,List.any_eq_true,Function.comp_apply,
    Bool.and_eq_true_iff,recognizes]
  apply exists_congr
  intro p
  apply and_congr_right
  intro _
  apply and_congr_right
  rintro ⟨w,u,path,rfl⟩
  obtain ⟨_,_,anchor⟩ := p.reached
  exact (guard_iff anchor _ _ _ _ p.checked (position_bound path _ _ p.checked)).symm

/-- This decoder is exact on the catalog iff any decoder could be. -/
theorem decoder_iff (catalog : List (Layout n old)) :
    (∀ p ∈ catalog, ∀ q ∈ catalog, compare p q (common p q) = none) ↔
      ∀ p ∈ catalog, p.servedBy (fun x next => decoder catalog next x = true) := by
  constructor
  · intro good p hp x seen next
    change (decoder catalog next x = true ↔ _)
    rw [decoded]
    refine ⟨?_,fun h => ⟨p,hp,seen,h⟩⟩
    rintro ⟨q,hq,other,yes⟩
    have agree := (complete _ _ _).mp (compare_none.mp (good q hq p hp))
    exact (agree x ⟨other,seen⟩ next).mp yes
  · intro serves p hp q hq
    exact (sharing ..).mpr ⟨_,serves p hp,serves q hq⟩

#koto_audit decoded
#koto_audit decoder_iff

/-- Growth of every count must preserve a positive decision. -/
def Increasing (f : Decision n) :=
  ∀ {x y}, Below x y → ∀ next, f x next → f y next

private theorem forces {p : Layout n old} {f : Decision n} (up : Increasing f)
    (exactAt : p.servedBy f) {x next} (yes : f x next) : p.permits x next := by
  intro w u run above
  have atCut := (exactAt _ ⟨w,u,run,rfl⟩ next).mp (up above next yes)
  exact atCut w u run (fun _ => Nat.le_refl _)

private theorem includes {r s : Option (Point n)} (pass : exclusive r s = none)
    {x} (hx : Reject r x) : Reject s x := by
  obtain ⟨y,rfl,le⟩ := hx
  cases s with
  | none => contradiction
  | some z =>
    have yz : ∀ i, y i ≤ z i := by simpa [exclusive] using pass
    exact ⟨_,rfl,trans le yz⟩

/-- On each report that p produces, can q also permit every
proposal that p permits? Test one projected maximum per entry. -/
def compatible (p q : Layout n old) : Bool :=
  (List.finRange n).all fun a =>
    (List.finRange n).all fun b =>
      (List.finRange (old (a,b) + 2)).all fun k =>
        (exclusive (q.table p.snapshots a b k) (p.table p.snapshots a b k)).isNone

theorem compatible_iff (p q : Layout n old) :
    compatible p q = true ↔ ∀ x, p.Observed x → ∀ next, p.permits x next → q.permits x next := by
  simp only [compatible,List.all_eq_true,List.mem_finRange,true_implies,Option.isNone_iff_eq_none]
  constructor
  · intro cover x hx next yes
    have ok : p.snapshots.admits x := hx
    rw [lookup p ok] at yes
    rw [lookup q ok]
    exact fun a b bad => yes a b (includes (cover a b _) bad)
  · intro cover a b k
    cases hit : exclusive (q.table p.snapshots a b k) (p.table p.snapshots a b k) with
    | none => rfl
    | some x =>
      obtain ⟨risk,clear⟩ := alone hit
      have ok := credible risk
      have yes := cover x ok _ ((one p ok a b k).mpr clear)
      exact ((one q ok a b k).mp yes ⟨x,risk,fun _ => Nat.le_refl _⟩).elim

def fuse (p q : Layout n old) : Decision n :=
  fun x next => p.permits x next ∧ q.permits x next

private theorem growing (p : Layout n old) : Increasing p.permits :=
  fun le _ yes w u path above => yes w u path (trans le above)

/-- A common increasing decision exists exactly when each room's
positive decisions survive the other room's future cuts. -/
theorem fusion (p q : Layout n old) :
    (compatible p q && compatible q p) = true ↔
      ∃ f, Increasing f ∧ p.servedBy f ∧ q.servedBy f := by
  rw [Bool.and_eq_true_iff,compatible_iff,compatible_iff]
  constructor
  · rintro ⟨pq,qp⟩
    exact ⟨fuse p q,fun le next h =>
      ⟨growing p le next h.1,growing q le next h.2⟩,
      fun x h next => ⟨And.left,fun yes => ⟨yes,pq x h next yes⟩⟩,
      fun x h next => ⟨And.right,fun yes => ⟨qp x h next yes,yes⟩⟩⟩
  · rintro ⟨f,up,hp,hq⟩
    exact ⟨fun x h next yes => forces up hq ((hp x h next).mpr yes),
      fun x h next yes => forces up hp ((hq x h next).mpr yes)⟩

/-- Compile the joint guard once per proposal and public ceiling.
No schedule, projection or layout test is needed when it runs. -/
def clauses (p q : Layout n old) (hi : Point n) (next : Capacity) :=
  RoleGuard.compile hi (receiverRows old next p.base p.room p.history ++
    receiverRows old next q.base q.room q.history)

theorem compiled (p q : Layout n old) {hi x : Point n} (le : Below x hi) (next : Capacity) :
    let cs := clauses p q hi next
    RoleGuard.execute x (RoleGuard.lower cs) = RoleGuard.direct x cs ∧
    ((RoleGuard.execute x (RoleGuard.lower cs)).1 = true ↔ fuse p q x next) := by
  obtain ⟨_,_,hp⟩ := p.reached
  obtain ⟨_,_,hq⟩ := q.reached
  refine ⟨RoleGuard.zero_overhead ..,?_⟩
  rw [RoleGuard.zero_overhead,RoleGuard.direct_value,clauses,RoleGuard.compose le]
  exact and_congr (guard_iff hp _ _ _ _ p.checked le).symm (guard_iff hq _ _ _ _ q.checked le).symm

#koto_audit Layout.later
#koto_audit tags
#koto_audit Domain.member
#koto_audit sharing
#koto_audit compatible_iff
#koto_audit fusion
#koto_audit compiled

namespace Example

open QueuedReplacement.Contexts

inductive Cleanup where
  | none | early | late
  deriving DecidableEq

private def buffer : Sequence.Resource := ⟨.buffer,0⟩

private def receiver : Cleanup → Endpoint
  | .none => tester [.recv 0 (.bool true)]
  | .early => ⟨.seq (.release buffer) (.seq (.recv .bool) (.seq .close (.pure .unit))),
      ⟨[buffer],some (.recv .bool .end)⟩,[0]⟩
  | .late => ⟨.seq (.recv .bool) (.seq .close (.seq (.release buffer) (.pure .unit))),
      ⟨[buffer],some (.recv .bool .end)⟩,[0]⟩

private def pair (c : Cleanup) : Network 2 :=
  fun i => if i = 0 then tester [.send 1 (.bool true)] else receiver c

private def order (c : Cleanup) (b : Fin 2) : List Turn :=
  let send := Turn.send 0 1 (.bool true)
  let take := Turn.recv 0 1 (.bool true)
  let first := if c = .early then [Turn.localAction 1] else []
  let last := if c = .late then [Turn.localAction 1] else []
  if b = 0 then first ++ [send,take,.localAction 1] ++ last ++ [.localAction 0]
  else [send,.localAction 0] ++ first ++ [take,.localAction 1] ++ last

private def oneSlot : Capacity := fun _ => 1

def layout (c : Cleanup) : Layout 2 oneSlot where
  room := ⟨pair c,empty⟩
  base := fun _ => 0
  history := order c
  reached := ⟨_,[],.nil⟩
  checked := by cases c <;> decide

theorem typed (c : Cleanup) (i : Fin 2) :
    Branch.check ((pair c) i).program ((pair c) i).state = some closed := by
  revert i
  cases c <;> decide

private def witness (q : Layout 2 oneSlot) (c : Option (Point 2)) :=
  (compare (layout .late) q (window c)).map fun w => (w.lane,w.width,w.lower 0,w.lower 1)

/-- An extra release after receiving is invisible to all width tests.
Moving it before the receive becomes visible at receiver position one.
A ceiling hiding that position makes the decisions coincide again. -/
theorem release_order :
    witness (layout .none) none = none ∧
    witness (layout .early) none = some ((0,1),0,2,1) ∧
    witness (layout .early) (some fun i => if i = 0 then 2 else 0) = none := by
  decide

#koto_audit typed
#koto_audit release_order

end Example

namespace RoundTrip
open QueuedReplacement.Contexts

/- The player sends twice and receives twice. Move only the two
releases at each end. Both roles keep precisely the same session. -/
private def slot : Capacity := fun _ => 1
private def scratch (i : Nat) : Sequence.Resource := ⟨.buffer,i⟩

private def roles (early : Bool) : Network 2 := fun i =>
  let s := Sequence.Action.send (.bool true)
  let r := Sequence.Action.recv .bool
  let a := Sequence.Action.release (scratch 0)
  let b := Sequence.Action.release (scratch 1)
  let player := i = 0
  let steps :=
    if player then
      if early then [a,b,s,s,r,r] else [s,s,r,a,b,r]
    else if early then [r,a,r,s,s,b] else [r,r,a,b,s,s]
  let session := Sequence.Session.send .bool (.send .bool (.recv .bool (.recv .bool .end)))
  ⟨steps.foldr Branch.Program.seq (.seq .close (.pure .unit)),
    ⟨[scratch 0,scratch 1],some (if player then session else session.dual)⟩,
    List.replicate 4 (if player then 1 else 0)⟩

private def order (early : Bool) (b : Fin 2) : List Turn :=
  let a := Turn.localAction 0
  let z := Turn.localAction 1
  let s := Turn.send 0 1 (.bool true)
  let r := Turn.recv 0 1 (.bool true)
  let u := Turn.send 1 0 (.bool true)
  let v := Turn.recv 1 0 (.bool true)
  if early then
    if b = 0 then [a,a,s,r,z,s,r,u,v,u,z,z,v,a]
    else [a,a,s,r,s,z,r,u,v,u,v,a,z,z]
  else
    if b = 0 then [s,r,s,r,z,z,u,v,u,z,a,a,v,a]
    else [s,r,s,r,z,z,u,v,a,a,u,v,a,z]

private def pair (early : Bool) : Layout 2 slot where
  room := ⟨roles early,empty⟩
  base := fun _ => 0
  history := order early
  reached := ⟨_,[],.nil⟩
  checked := by cases early <;> decide +kernel

theorem typed (early : Bool) (i : Fin 2) :
    Branch.check ((roles early) i).program ((roles early) i).state = some closed := by
  revert i
  cases early <;> decide

private def sample (early : Bool) := (order early 0).take (if early then 6 else 4)
private def point (early : Bool) := positions (pair early).base (sample early)
private def retire := onRoute slot (0,1) 0

private theorem observed (early : Bool) : (pair early).Observed (point early) := by
  have ok : accepts slot (pair early).room (sample early) = true := by cases early <;> decide
  exact ⟨_,_,checked_run ok,rfl⟩

private theorem retirement (early : Bool) :
    (pair early).permits (point early) retire ↔ early = false := by
  obtain ⟨_,_,path⟩ := (pair early).reached
  have le : Below (point early) (point early) := fun _ => Nat.le_refl _
  rw [Layout.permits,guard_iff path _ _ _ _ (pair early).checked le]
  cases early <;> decide +kernel

/-- A tag can be omitted on shared snapshots. Yet the late-release
player has finished sending at (2,2), while the early-release player
has an outstanding message at (4,2). Approval cannot persist. -/
theorem separation :
    (∃ f, (pair false).servedBy f ∧ (pair true).servedBy f) ∧
    ¬∃ f, Increasing f ∧ (pair false).servedBy f ∧ (pair true).servedBy f := by
  constructor
  · apply (sharing ..).mp
    apply Option.isNone_iff_eq_none.mp
    decide +kernel
  rintro ⟨f,up,late,early⟩
  have le : Below (point false) (point true) := by unfold Below; decide
  have yes := (late _ (observed false) retire).mpr ((retirement false).mpr rfl)
  have no := (early _ (observed true) retire).mp (up le retire yes)
  exact Bool.noConfusion ((retirement true).mp no)

theorem answers :
    decoder [pair false,pair true] retire (point false) = true ∧
    decoder [pair false,pair true] retire (point true) = false := by
  decide +kernel

#koto_audit answers
#koto_audit typed
#koto_audit separation

end RoundTrip
end Koto.Link.Buffered.Resize.Comparison
