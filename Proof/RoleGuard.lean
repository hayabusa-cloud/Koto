import Proof.BufferedCheck
import Proof.ObserverSchedule
import Proof.QueuedReplacement
import Proof.ReportGuard

/-! Compile open agreement at a held participant to a condition on progress
reports. Search proposes cuts. Only replay and a covering argument admit them. -/
namespace Koto.Link.Buffered.RoleGuard

open Koto.Lifetime.Causal (Below)
open QueuedReplacement (Inbox Equivalent distinguish)
open Resize.Reports (Passes maxima sparse permits Clause)

abbrev Point (n : Nat) := Fin n → Nat
variable {n : Nat}

def pos (w : List Turn) : Point n := fun i => (localWord i w).length

/-- Sender commitments reconstruct the messages remaining after a fixed past.
An unobserved sender contributes the empty prefix. -/
def inbox (r : Fin n) (past : List Port) (ref : List Turn) (x : Point n) : Inbox :=
  fun j => if h : j < n then
    (outgoing r ((localWord j ref).take (x ⟨j,h⟩))).drop (incoming j past).length
  else []

theorem extends_inbox {x y : Point n} (le : Below x y) (r : Fin n) (p h) (j) :
    (inbox r p h x j).IsPrefix (inbox r p h y j) := by
  unfold inbox
  split
  · next small =>
      have pre : (outgoing r ((localWord j h).take (x ⟨j,small⟩))).IsPrefix
          (outgoing r ((localWord j h).take (y ⟨j,small⟩))) :=
        List.IsPrefix.filterMap _ (List.take_prefix_take_left (le ⟨j,small⟩))
      obtain ⟨tail,eq⟩ := pre
      rw [← eq,List.drop_append]
      exact ⟨_,rfl⟩
  · exact List.prefix_refl _

theorem reconstruct {cap} {initial : Network n} {w ref u f}
    (run : Run cap ⟨initial,empty⟩ w u) (reference : Run cap ⟨initial,empty⟩ ref f)
    (stop : Stopped cap f) (r : Fin n) :
    inbox r (localWord r w) ref (pos w) = fun j => u.queues (j,r) := by
  funext j
  by_cases small : j < n
  · have pre := ((prefix_iff reference stop w).mp ⟨u,run⟩).2.2 r
    have atRole : (localWord r ref).take (localWord r w).length = localWord r w := by
      obtain ⟨_,eq⟩ := pre
      rw [← eq]; simp
    have q := queue_at_positions run reference stop ⟨j,small⟩ r
    simpa [inbox,small,pos,empty,atRole] using q.symm
  · have absent : localWord j w = [] := by
      apply List.filterMap_eq_nil_iff.mpr
      intro e mem
      have legal := e.actor_lt (List.all_eq_true.mp ((run_iff ..).mp run).1 e mem)
      simp [Turn.view,show j ≠ e.actor by omega]
    rw [queue_after ((run_iff ..).mp run).2.1, sent_local, absent]
    simp [inbox,small,empty,outgoing]

private def fits (x y : Point n) : Bool := (List.finRange n).all fun i => decide (x i ≤ y i)

private theorem fits_iff {x y : Point n} : fits x y = true ↔ Below x y := by
  simp [fits,Koto.Lifetime.Causal.Below]

/-- Replay one execution under all the upper bounds simultaneously. -/
def full (cap : Capacity) (s : Room n) (hi : Point n) (z : List Turn) : Bool :=
  accepts cap s z && fits (pos z) hi &&
    (List.finRange n).all fun i => !ready cap (after cap s z) i || decide (pos z i = hi i)

theorem greatest {cap} {s : Room n} {hi z} (checked : full cap s hi z = true) :
    Run cap s z (after cap s z) ∧ Below (pos z) hi ∧
    ∀ {w u}, Run cap s w u → Below (pos w) hi → Below (pos w) (pos (n := n) z) := by
  simp only [full, Bool.and_eq_true_iff, fits_iff, List.all_eq_true] at checked
  obtain ⟨⟨ok,bound⟩,stalled⟩ := checked
  refine ⟨checked_run ok,bound,?_⟩
  intro w u run within
  let limits := (List.finRange n).map fun i => (i.val,hi i)
  have counts {v} (le : Below (pos v) hi) : ∀ b ∈ limits,
      Concurrent.Observer.count (Turn.view b.1) v ≤ b.2 := by
    intro b mem
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp mem
    exact le i
  have stop : ∀ e t, Step cap (after cap s z) e t → ∃ b ∈ limits,
      Concurrent.Observer.count (Turn.view b.1) z = b.2 ∧ (e.view b.1).isSome = true := by
    intro e t st
    let i : Fin n := ⟨e.actor,e.actor_lt st.legal⟩
    have atLimit : pos z i = hi i := by
      have active : ready cap (after cap s z) i = true := st.ready
      simpa [active] using stalled i (List.mem_finRange i)
    exact ⟨(i.val,hi i), List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩, atLimit,
      by simp [Turn.view,i]⟩
  obtain ⟨_,_,words⟩ := Concurrent.Observer.bounded_complete (commutes cap n) limits
    (checked_run ok) (counts bound) stop run (counts within)
  intro i
  have eq := congrArg List.length (words i)
  simp only [List.filterMap_append, List.length_append] at eq
  change (w.filterMap (Turn.view i)).length ≤ (z.filterMap (Turn.view i)).length
  omega

/-- A safe floor covers all larger inboxes. At a terminal box, a maximal
execution either misses its floor or witnesses failure. -/
inductive Plan (n : Nat) where
  | clear
  | last (word : List Turn)
  | split (i : Fin n) (k : Nat) (left right : Plan n)

private def capAt (hi : Point n) (i : Fin n) (k : Nat) : Point n :=
  fun j => if j = i then min (hi j) k else hi j

private def raiseAt (lo : Point n) (i : Fin n) (k : Nat) : Point n :=
  fun j => if j = i then max (lo j) (k+1) else lo j

def rows (lo : Point n) : Plan n → List (Point n)
  | .clear => []
  | .last z => if fits lo (pos z) then [pos z] else []
  | .split i k l r => rows lo l ++ rows (raiseAt lo i k) r

def check (cap : Capacity) (s : Room n) (test : Point n → Bool) (lo hi : Point n) :
    Plan n → Bool
  | .clear => test lo
  | .last z => full cap s hi z && !(fits lo (pos z) && test (pos z))
  | .split i k l r => check cap s test lo (capAt hi i k) l &&
      check cap s test (raiseAt lo i k) hi r

theorem step_of_ready {cap} {s : Room n} {i : Fin n} (ok : ready cap s i = true) :
    ∃ e t, Step cap s e t ∧ e.actor = i.val := by
  unfold ready at ok
  cases pick : proposed i (s.roles i) s.queues with
  | none => simp [pick] at ok
  | some e =>
    have actor : e.actor = i.val := by
      unfold proposed at pick
      cases offer : (s.roles i).offer with
      | none => simp [offer] at pick
      | some op =>
        cases op with
        | localAction | send => simp [offer] at pick; subst e; rfl
        | recv a =>
          cases hd : (s.queues (a,i)).head? <;> simp [offer,hd] at pick
          subst e
          rfl
    simp only [pick, Option.any_some, Bool.and_eq_true_iff] at ok
    obtain ⟨⟨legal,can⟩,wire⟩ := ok
    let destination := (tick (s.roles i) e.port).get can
    let t : Room n := ⟨fun j => if j = i then destination else s.roles j,
      (drive cap s.queues e).get wire⟩
    refine ⟨e,t,⟨legal,?_,Option.some_get _ |>.symm⟩,actor⟩
    intro j
    by_cases eq : j = i
    · subst j
      simp [Turn.view,actor,t,localStep,destination]
    · have ne : j.val ≠ i.val := fun h => eq (Fin.ext h)
      simp [Turn.view,actor,ne,t,localStep,eq]

/-- A stopped reference bounds every capped search, including searches
that cannot reach the hold. -/
theorem full_exists {cap} {s f : Room n} {h} (ref : Run cap s h f) (stop : Stopped cap f)
    (hi : Point n) : ∃ z, full cap s hi z = true := by
  suffices go : ∀ fuel : Nat, ∀ {w u}, Run cap s w u → Below (pos w) hi →
      h.length ≤ w.length + fuel → ∃ z, full cap s hi z = true by
    exact go h.length (w := []) .nil (fun _ => Nat.zero_le _) (by simp)
  intro fuel
  induction fuel with
  | zero | succ fuel ih =>
    intro w u path bound size
    have ok := (accepts_iff s w).mpr ⟨u,path⟩
    have replay := checked_run ok
    by_cases done : full cap s hi w = true
    · exact ⟨w,done⟩
    have found : ∃ i : Fin n, ready cap (after cap s w) i = true ∧ pos w i < hi i := by
      apply Classical.byContradiction
      intro no
      apply done
      refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨ok,fits_iff.mpr bound⟩,
        List.all_eq_true.mpr ?_⟩
      intro i _
      cases active : ready cap (after cap s w) i with
      | false => rfl
      | true =>
        have eq := Nat.le_antisymm (bound i) (Nat.le_of_not_gt fun lt => no ⟨i,active,lt⟩)
        simp [eq]
    obtain ⟨i,active,lt⟩ := found
    obtain ⟨e,t,step,actor⟩ := step_of_ready active
    have ext : Run cap s (w ++ [e]) t := replay.append (.cons step .nil)
    have fitsNext : Below (pos (w ++ [e])) hi := by
      intro j
      by_cases eq : j = i
      · subst j
        simpa [pos,localWord,Turn.view,actor] using Nat.succ_le_of_lt lt
      · have ne : j.val ≠ i.val := fun h => eq (Fin.ext h)
        simpa [pos,localWord,Turn.view,actor,ne] using bound j
    first
    | exact ih ext fitsNext (by simp; omega)
    | obtain ⟨tail,_,len,_⟩ := complete_prefix ext ref stop
      simp only [List.length_append,List.length_singleton] at len
      omega

private def width (lo hi : Point n) := ((List.finRange n).map fun i => hi i - lo i).sum

private theorem narrower {x y : Point n} (le : Below x y) (i : Fin n) (lt : x i < y i) :
    ((List.finRange n).map x).sum < ((List.finRange n).map y).sum := by
  have weak (is : List (Fin n)) : (is.map x).sum ≤ (is.map y).sum := by
    induction is with
    | nil => exact Nat.le_refl _
    | cons a _ ih => simpa using Nat.add_le_add (le a) ih
  suffices strict : ∀ is : List (Fin n), i ∈ is → (is.map x).sum < (is.map y).sum by
    exact strict _ (List.mem_finRange i)
  intro is
  induction is with
  | nil => simp
  | cons a as ih =>
    intro mem
    rcases List.mem_cons.mp mem with rfl | rest
    · simpa using Nat.add_lt_add_of_lt_of_le lt (weak as)
    · simpa using Nat.add_lt_add_of_le_of_lt (le a) (ih rest)

/-- Even without a good heuristic, split a changing coordinate until the
test holds at the floor or the maximal execution refutes it. -/
theorem complete {cap} {s f : Room n} {h} (ref : Run cap s h f) (stop : Stopped cap f)
    (test : Point n → Bool) (lo hi : Point n) : ∃ t, check cap s test lo hi t = true := by
  by_cases good : test lo = true
  · exact ⟨.clear, good⟩
  obtain ⟨z,fullZ⟩ := full_exists ref stop hi
  by_cases hit : (fits lo (pos z) && test (pos z)) = true
  · obtain ⟨low,yes⟩ := Bool.and_eq_true_iff.mp hit
    have low' := fits_iff.mp low
    have high := (greatest fullZ).2.1
    have gap : ∃ i, lo i < pos z i := by
      apply Classical.byContradiction
      intro none
      have eq : lo = pos z := funext fun i =>
        Nat.le_antisymm (low' i) (Nat.le_of_not_gt fun lt => none ⟨i,lt⟩)
      exact good (eq ▸ yes)
    obtain ⟨i,gap⟩ := gap
    have slack := Nat.lt_of_lt_of_le gap (high i)
    have left : width lo (capAt hi i (lo i)) < width lo hi := by
      apply narrower _ i
      · simp [capAt]; omega
      · intro j
        dsimp [capAt]
        split <;> omega
    have right : width (raiseAt lo i (lo i)) hi < width lo hi := by
      apply narrower _ i
      · simp [raiseAt]; omega
      · intro j
        dsimp [raiseAt]
        split <;> omega
    obtain ⟨l,certL⟩ := complete ref stop test lo (capAt hi i (lo i))
    obtain ⟨r,certR⟩ := complete ref stop test (raiseAt lo i (lo i)) hi
    exact ⟨.split i (lo i) l r,by simp only [check,certL,certR,Bool.and_self]⟩
  · have miss := Bool.eq_false_iff.mpr hit
    exact ⟨.last z,by rw [check,fullZ,miss]; rfl⟩
termination_by width lo hi

/-- The decision variable x is a lower report. It need not be a reachable cut. -/
theorem boxes {cap} {s : Room n} {test : Point n → Bool}
    (mono : ∀ a b, Below a b → test a = true → test b = true)
    {lo hi t} (valid : check cap s test lo hi t = true) (x : Point n) :
    Passes (rows lo t) x ↔
      ∀ {w u}, Run cap s w u → Below lo (pos w) → Below (pos w) hi →
        Below x (pos w) → test (pos w) = true := by
  induction t generalizing lo hi with
  | clear =>
    exact ⟨fun _ _ _ _ low _ _ => mono _ _ low valid,fun _ => by simp [Passes,rows]⟩
  | last z =>
    rw [check,Bool.and_eq_true_iff] at valid
    obtain ⟨run,bound,maximal⟩ := greatest valid.1
    constructor
    · intro pass w u path low high seen
      have le := maximal path high
      have ok : fits lo (pos z) = true :=
        fits_iff.mpr fun i => Nat.le_trans (low i) (le i)
      exact False.elim (pass (pos z) (by simp [rows,ok]) (fun i => Nat.le_trans (seen i) (le i)))
    · intro safe r mem seen
      simp only [rows] at mem
      split at mem
      next fitsLo =>
        cases List.mem_singleton.mp mem
        have good := safe run (fits_iff.mp fitsLo) bound seen
        simp [fitsLo,good] at valid
      next => contradiction
  | split i k l r left right =>
    rw [check,Bool.and_eq_true_iff] at valid
    have parts : Passes (rows lo (.split i k l r)) x ↔
        Passes (rows lo l) x ∧ Passes (rows (raiseAt lo i k) r) x := by
      simp only [Passes,rows,List.forall_mem_append]
    rw [parts,left valid.1,right valid.2]
    constructor
    · intro both w u run low high seen
      by_cases h : pos w i ≤ k
      · apply both.1 run low _ seen
        intro j
        by_cases eq : j = i
        · subst j; simpa [capAt] using Nat.le_min.mpr ⟨high i,h⟩
        · simpa [capAt,eq] using high j
      · apply both.2 run _ high seen
        intro j
        by_cases eq : j = i
        · subst j; simpa [raiseAt] using Nat.max_le.mpr ⟨low i,Nat.lt_of_not_ge h⟩
        · simpa [raiseAt,eq] using low j
    · intro safe
      constructor
      · intro w u run low high seen
        apply safe run low _ seen
        intro j
        have h := high j
        unfold capAt at h
        split at h <;> omega
      · intro w u run low high seen
        apply safe run _ high seen
        intro j
        have h := low j
        unfold raiseAt at h
        split at h <;> omega


/-- At a reachable point the exact current counts suffice, including
when the cut itself differs from the reference interleaving. -/
theorem current {cap} {s : Room n} {test : Point n → Bool}
    (mono : ∀ a b, Below a b → test a = true → test b = true)
    {lo hi t} (valid : check cap s test lo hi t = true) {w u} (run : Run cap s w u)
    (low : Below lo (pos w)) (high : Below (pos w) hi) :
    Passes (rows lo t) (pos w) ↔ test (pos w) = true := by
  rw [boxes mono valid]
  exact ⟨fun pass => pass run low high (fun _ => Nat.le_refl _),
    fun ok _ _ _ _ _ seen => mono _ _ seen ok⟩

def floorAt (r : Fin n) (held : Nat) : Point n := fun i => if i = r then held else 0

def agrees (r : Fin n) (p : List Port) (ref : List Turn) (a b : Endpoint) (x : Point n) :=
  (distinguish (inbox r p ref x) a b).isNone

theorem agrees_iff {r : Fin n} {p ref a b x} :
    agrees r p ref a b x = true ↔ Equivalent (inbox r p ref x) a b := by
  rw [agrees, Option.isNone_iff_eq_none, QueuedReplacement.indistinguishable_iff]

def compile (hi : Point n) (bad : List (Point n)) : List (Clause n) :=
  (maxima bad).map (sparse hi)

theorem compile_iff {hi x : Point n} (credible : Below x hi) (bad : List (Point n)) :
    permits (compile hi bad) x = true ↔ Passes bad x :=
  (Resize.Reports.permits_sparse _ credible).trans (Resize.Reports.passes_maxima bad x)

/-- Agreement at all reachable cuts consistent with the reports, for all
open port experiments. The fixed peers may realize only some experiments. -/
def Safe (cap : Capacity) (s : Room n) (r : Fin n) (held : Nat) (a b : Endpoint)
    (x : Point n) : Prop :=
  ∀ {w u}, Run cap s w u → (localWord r w).length = held → Below x (pos w) →
    Equivalent (fun j => u.queues (j,r)) a b

theorem exact {cap} {initial : Network n} {ref f}
    (reference : Run cap ⟨initial,empty⟩ ref f) (stop : Stopped cap f)
    {r : Fin n} {p : List Port} {hi : Point n} {a b t}
    (atHold : hi r = p.length)
    (covers : ∀ {w u}, Run cap ⟨initial,empty⟩ w u →
      (localWord r w).length = p.length → localWord r w = p ∧ Below (pos w) hi)
    (checked : check cap ⟨initial,empty⟩ (agrees r p ref a b) (floorAt r p.length) hi t = true)
    {x} (credible : Below x hi) :
    permits (compile hi (rows (floorAt r p.length) t)) x = true ↔
      Safe cap ⟨initial,empty⟩ r p.length a b x := by
  have mono : ∀ y z, Below y z → agrees r p ref a b y = true → agrees r p ref a b z = true :=
    fun _ _ le ok => agrees_iff.mpr (QueuedReplacement.more_information (extends_inbox le r p ref)
      (agrees_iff.mp ok))
  rw [compile_iff credible,boxes mono checked]
  constructor
  · intro pass w u run here seen
    obtain ⟨past,bound⟩ := covers run here
    have low : Below (floorAt r p.length) (pos w) := by
      intro i
      by_cases same : i = r
      · subst i; simp [floorAt,pos,here]
      · simp [floorAt,same]
    have eq := agrees_iff.mp (pass run low bound seen)
    rw [← past,reconstruct run reference stop] at eq
    exact eq
  · intro safe w u run low high seen
    have here : (localWord r w).length = p.length :=
      Nat.le_antisymm (atHold ▸ high r) (by simpa [floorAt,pos] using low r)
    apply agrees_iff.mpr
    rw [← (covers run here).1,reconstruct run reference stop]
    exact safe run here seen

/-- Two obligations on the same counts compose before or after eliminating
subordinate counterexamples. -/
theorem compose {hi x : Point n} (credible : Below x hi) (as bs : List (Point n)) :
    permits (compile hi (as ++ bs)) x = true ↔
      permits (compile hi as) x = true ∧ permits (compile hi bs) x = true := by
  simp only [compile_iff credible,Passes,List.forall_mem_append]

theorem incomparable (bad : List (Point n)) : Resize.Reports.Incomparable (maxima bad) := by
  have aux (rs : List (Point n)) (apart : rs.Pairwise (fun a b => ¬Below a b ∧ ¬Below b a)) :
      Resize.Reports.Incomparable rs := by
    induction rs with
    | nil => simp [Resize.Reports.Incomparable]
    | cons a rs ih =>
      obtain ⟨head,tail⟩ := List.pairwise_cons.mp apart
      intro b hb c hc le
      rcases List.mem_cons.mp hb with rfl | mb <;> rcases List.mem_cons.mp hc with rfl | mc
      · rfl
      · exact False.elim ((head _ mc).1 le)
      · exact False.elim ((head _ mb).2 le)
      · exact ih tail _ mb _ mc le
  exact aux _ (Resize.Reports.maxima_pairwise bad)

/-- Every other row presentation of this predicate must contain each
maximal counterexample. This does not bound arbitrary Boolean circuits. -/
theorem essential {bad other : List (Point n)}
    (same : ∀ x, Passes bad x ↔ Passes other x) : maxima bad ⊆ other := by
  exact Resize.Reports.necessary_rows (incomparable bad) fun x =>
    (Resize.Reports.passes_maxima bad x).trans (same x)

/-- A retained counterexample comes from an actual run within the bounds. -/
theorem realized {cap} {s : Room n} {test lo hi t}
    (ok : check cap s test lo hi t = true) {r} (member : r ∈ maxima (rows lo t)) :
    ∃ w u, Run cap s w u ∧ pos w = r ∧ Below lo r ∧ Below r hi := by
  replace member := essential (other := rows lo t) (fun _ => Iff.rfl) member
  induction t generalizing lo hi with
  | clear => simp [rows] at member
  | last z =>
    rw [check,Bool.and_eq_true_iff] at ok
    obtain ⟨run,bound,_⟩ := greatest ok.1
    simp only [rows] at member
    split at member
    next met =>
      cases List.mem_singleton.mp member
      exact ⟨_,_,run,rfl,fits_iff.mp met,bound⟩
    next => contradiction
  | split i k l r left right =>
    rw [check,Bool.and_eq_true_iff] at ok
    rcases List.mem_append.mp member with a | b
    · obtain ⟨w,u,path,eq,low,high⟩ := left ok.1 a
      refine ⟨w,u,path,eq,low,fun j => ?_⟩
      have atJ := high j
      unfold capAt at atJ
      split at atJ <;> omega
    · obtain ⟨w,u,path,eq,low,high⟩ := right ok.2 b
      refine ⟨w,u,path,eq,fun j => ?_,high⟩
      have atJ := low j
      unfold raiseAt at atJ
      split at atJ <;> omega


/-- A direct short-circuit guard reads a count and compares it to a constant.
Trace the tests in evaluation order, including repeated reads. -/
def probes (x : Point n) : Clause n → Clause n
  | [] => []
  | (i,k) :: rest => (i,k) :: if k ≤ x i then [] else probes x rest

def direct (x : Point n) : List (Clause n) → Bool × Clause n
  | [] => (true,[])
  | c :: cs =>
    let tail := if c.any (fun (i,k) => decide (k ≤ x i)) then direct x cs else (false,[])
    (tail.1, probes x c ++ tail.2)

theorem direct_value (x : Point n) (cs : List (Clause n)) :
    (direct x cs).1 = permits cs x := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    unfold permits at *
    simp only [direct,List.all_cons]
    cases c.any (fun (i,k) => decide (k ≤ x i)) <;>
      simp only [ih,Bool.false_and,Bool.true_and,ite_true,Bool.false_eq_true,ite_false]

/-- Targets have only constant exits and conditional branches. The success
continuation of each clause can be shared by all of its tests. -/
inductive Code (n : Nat) where
  | done (b : Bool)
  | branch (i : Fin n) (k : Nat) (yes no : Code n)

def lowerClause (next : Code n) : Clause n → Code n
  | [] => .done false
  | (i,k) :: rest => .branch i k next (lowerClause next rest)

def lower : List (Clause n) → Code n
  | [] => .done true
  | c :: cs => lowerClause (lower cs) c

def execute (x : Point n) : Code n → Bool × Clause n
  | .done b => (b,[])
  | .branch i k yes no =>
    let tail := if k ≤ x i then execute x yes else execute x no
    (tail.1, (i,k) :: tail.2)

private theorem lower_clause (x : Point n) (next : Code n) (c : Clause n) :
    execute x (lowerClause next c) =
      let tail := if c.any (fun (i,k) => decide (k ≤ x i)) then execute x next else (false,[])
      (tail.1, probes x c ++ tail.2) := by
  induction c with
  | nil => rfl
  | cons t rest ih =>
    obtain ⟨i,k⟩ := t
    by_cases h : k ≤ x i
    · simp [lowerClause,execute,probes,h]
    · have skip : ((i,k) :: rest).any (fun (i,k) => decide (k ≤ x i)) =
          rest.any (fun (i,k) => decide (k ≤ x i)) := by
        change (decide (k ≤ x i) || _) = _
        rw [decide_eq_false h,Bool.false_or]
      simp only [lowerClause,execute,probes,ite_eq_right h,ih,skip,List.cons_append]

/-- Exact dynamic test trace. The trace is observation instrumentation, not
a data structure required by the target. No claim about machine latency. -/
theorem zero_overhead (x : Point n) (cs : List (Clause n)) :
    execute x (lower cs) = direct x cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih => rw [lower,lower_clause,ih,direct]

/-- Simultaneous changes on a common cut can use separate open checks.
No endpoint must predict the new code of any peer. -/
theorem install {cap : Capacity} {s : Room n} {dest : Network n}
    (checked : ∀ i : Fin n, Equivalent (fun j => s.queues (j,i)) (s.roles i) (dest i)) (z : List Turn) :
    let d : Room n := ⟨dest,s.queues⟩
    (∀ {f}, Run cap s z f → ∃ g, Run cap d z g ∧ f.queues = g.queues ∧
      ∀ i, QueuedReplacement.view (f.roles i) = QueuedReplacement.view (g.roles i)) ∧
    (∀ {g}, Run cap d z g → ∃ f, Run cap s z f ∧ f.queues = g.queues ∧
      ∀ i, QueuedReplacement.view (f.roles i) = QueuedReplacement.view (g.roles i)) := by
  intro d
  let known := fun (i : Fin n) (j : Nat) => s.queues (j,i)
  constructor
  · exact fun run => QueuedReplacement.transfer (s := s) (d := d) rfl known
      (fun _ _ => List.prefix_refl _) checked run
  · intro g run
    obtain ⟨f,back,q,v⟩ := QueuedReplacement.transfer (s := d) (d := s) rfl known
      (fun _ _ => List.prefix_refl _) (fun i p => (checked i p).symm) run
    exact ⟨f,back,q.symm,fun i => (v i).symm⟩

end Koto.Link.Buffered.RoleGuard
