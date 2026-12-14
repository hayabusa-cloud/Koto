import Proof.PortLink
import Proof.CausalSchedule

/-! A rendezvous plan fixes which occurrences correspond. Histories may
    stop between the two commits of any number of exchanges. -/
namespace Koto.Port.Cut
open Lifetime.Causal

structure Graph where
  edges : List (Dependency Nat)
  limit : Counts Nat

/-- Split an exchange into its two host calls. The projection of a return
    has no host occurrence. Each edge points back to one producer. -/
def layout (x : Counts Nat) : List Beat → Graph
  | [] => ⟨[], x⟩
  | .localStep i op :: bs => layout (if calls op = 1 then nextCount x i else x) bs
  | .exchange i j .. :: bs =>
    let y := nextCount x i
    let tail := layout (nextCount y j) bs
    ⟨⟨⟨j,y j⟩,⟨i,x i⟩⟩ :: tail.edges, tail.limit⟩

private theorem grows (x : Counts Nat) (b i : Nat) : x i ≤ nextCount x b i := by
  simp [nextCount]
  split <;> omega

private theorem past {ds : List (Dependency Nat)} {x y : Counts Nat}
    (d : Dependency Nat) (path : Schedulable ds x y)
    (before : d.event.index < x d.event.lane) : Schedulable (d :: ds) x y := by
  induction path with
  | done => exact .done
  | @step x y i ready _ ih =>
    refine .step i ?_ (ih (Nat.lt_of_lt_of_le before (grows x i _)))
    intro e mem role idx
    rcases List.mem_cons.mp mem with rfl | old
    · rw [role,idx] at before
      exact (Nat.lt_irrefl _ before).elim
    · exact ready e old role idx

private def Ahead (x : Counts Nat) (ds : List (Dependency Nat)) :=
  ∀ d ∈ ds, x d.event.lane ≤ d.event.index

private theorem first {ds : List (Dependency Nat)} {x : Counts Nat} {i : Nat}
    (future : Ahead (nextCount x i) ds) : Enabled ds x i := by
  intro d mem role idx
  have := future d mem
  simp [nextCount,role,idx] at this
  omega

private theorem feasible (bs : List Beat) (x : Counts Nat) :
    Ahead x (layout x bs).edges ∧ Schedulable (layout x bs).edges x (layout x bs).limit := by
  induction bs generalizing x with
  | nil => exact ⟨by simp [Ahead,layout], .done⟩
  | cons b bs ih =>
    cases b with
    | localStep i a =>
      simp only [layout]
      split
      · obtain ⟨f,h⟩ := ih (nextCount x i)
        exact ⟨fun d m => Nat.le_trans (grows x i _) (f d m), .step i (first f) h⟩
      · exact ih x
    | exchange i j a b =>
      let y := nextCount x i
      let z := nextCount y j
      let d : Dependency Nat := ⟨⟨j,y j⟩,⟨i,x i⟩⟩
      obtain ⟨f,h⟩ := ih z
      have future : Ahead y (d :: (layout z bs).edges) := by
        intro e m
        rcases List.mem_cons.mp m with rfl | old
        · exact Nat.le_refl _
        · exact Nat.le_trans (grows y j _) (f e old)
      have sent : Enabled (d :: (layout z bs).edges) y j := by
        intro e m role idx
        rcases List.mem_cons.mp m with rfl | old
        · simp [d,y,nextCount]
        · exact first f e old role idx
      exact ⟨fun e m => Nat.le_trans (grows x i _) (future e m),
        .step i (first future) (.step j sent (past d h (by simp [d,y,nextCount])))⟩

def graph (bs : List Beat) := layout (fun _ => 0) bs

def counts (xs : List Nat) : Counts Nat := fun i => xs[i]?.getD 0

def closed (g : Graph) (xs : List Nat) : Bool :=
  xs.zipIdx.all (fun (n,i) => n ≤ g.limit i) &&
  g.edges.all fun d => decide (d.event.index < counts xs d.event.lane →
    d.requires.index < counts xs d.requires.lane)

theorem closed_iff (g : Graph) (xs : List Nat) :
    closed g xs = true ↔ Valid g.edges g.limit (counts xs) := by
  simp only [closed, Bool.and_eq_true_iff, List.all_eq_true, decide_eq_true_eq, Valid, Consistent]
  apply and_congr_left'
  constructor
  · intro h i
    unfold counts
    cases he : xs[i]? with
    | none => exact Nat.zero_le _
    | some n => exact h (n,i) (List.mem_zipIdx_iff_getElem?.mpr he)
  · intro h pair mem
    have e := List.mem_zipIdx_iff_getElem?.mp mem
    simpa [counts,e] using h pair.2

/-- No global timestamp or search through interleavings is needed. The
    suffix is a logical path, conditional on future host service. -/
theorem reachable_iff (bs : List Beat) (xs : List Nat) :
    closed (graph bs) xs = true ↔
      Schedulable (graph bs).edges (fun _ => 0) (counts xs) ∧
      Schedulable (graph bs).edges (counts xs) (graph bs).limit :=
  (closed_iff ..).trans (valid_iff_schedulable (feasible bs (fun _ => 0)).2 _)

/-- Tickets identify logical resources, independently of request keys. -/
structure Mark where
  op : String
  peer : Option Nat
  ticket : Nat
  deriving DecidableEq, Repr

abbrev Entry := Mark × Option Nat

def operation : Op → String
  | .send .. => "send"
  | .recv .. => "recv"
  | .acquire .. => "acquire"
  | .release .. => "release"
  | .delegate .. => "delegate"
  | .accept .. => "accept"
  | .close => "close"
  | .ret .. => "return"

def expected (bs : List Beat) (vs : List (Option Nat)) (ts : List (Nat × Nat)) (i : Nat) :
    List Entry :=
  (bs.zip (vs.zip ts)).filterMap fun (beat,v,a,b) => do
    let op ← beat.atRole i
    guard (calls op = 1)
    let ticket := match beat with
      | .exchange _ j .. => if i = j then b else a
      | _ => a
    return (⟨operation op,beat.peer i,ticket⟩,v)

/-- Each retry names the same operation and peer. Only a commitment
    carries a value or a ticket. -/
def agrees : List Entry → List Mark → List Reply → Bool
  | _, [], [] => true
  | e::es, m::ms, (true,v)::rs => decide ((m,v) = e) && agrees es ms rs
  | e::es, m::ms, (false,v)::rs =>
    decide (m = {e.1 with ticket := 0} ∧ v = none) && agrees (e::es) ms rs
  | _, _, _ => false

def commits (ms : List Mark) (rs : List Reply) : List Entry :=
  (ms.zip rs).filterMap fun (m,ok,v) => if ok then some (m,v) else none

theorem prefix_agreement {es ms rs} (h : agrees es ms rs) :
    (commits ms rs) <+: es := by
  induction rs generalizing es ms with
  | nil => cases ms <;> simp [agrees,commits] at *
  | cons r rs ih =>
    obtain ⟨ok,v⟩ := r
    cases ms with
    | nil => cases es <;> simp [agrees] at h
    | cons m ms =>
      cases es with
      | nil => simp [agrees] at h
      | cons e es =>
        cases ok <;> simp [agrees] at h
        · exact ih h.2
        · obtain ⟨tail,eq⟩ := ih h.2
          exact ⟨tail, by rw [← h.1, ← eq]; rfl⟩

structure Row where
  service : Service
  marks : List Mark

def Row.entries (r : Row) := commits r.marks (attempts r.service.log)

def Row.aligned (r : Row) (p : Interface) (limit : Nat) (es : List Entry) : Bool :=
  r.service.initial == start p &&
  r.service.budget == List.replicate (remaining (erase (start p))) limit &&
  agrees es r.marks (attempts r.service.log)

theorem role_prefix {r : Row} {p limit es} (h : r.aligned p limit es) :
    r.entries <+: es ∧
    execute (erase (start p)) (attempts r.service.log) = some (erase r.service.final) ∧
    remaining (erase r.service.final) = r.service.residual.length := by
  simp only [Row.aligned, Bool.and_eq_true_iff, beq_iff_eq] at h
  have ex := direct r.service.observed
  exact ⟨prefix_agreement h.2, h.1.1 ▸ ex, consumption ex r.service.paid r.service.aligned⟩

def positions (rows : List Row) := rows.map fun r => r.entries.length

def aligned (ps : List Interface) (bs : List Beat) (vs : List (Option Nat)) (ts : List (Nat × Nat))
    (limit : Nat) (rows : List Row) : Bool :=
  ps.length == rows.length && bs.length == vs.length && bs.length == ts.length &&
  (rows.zip ps).zipIdx.all fun ((r,p),i) => r.aligned p limit (expected bs vs ts i)

theorem projections {ps bs vs ts limit rows} (h : aligned ps bs vs ts limit rows)
    {r : Row} {p i} (mem : ((r,p),i) ∈ (rows.zip ps).zipIdx) :
    r.entries <+: expected bs vs ts i ∧
    execute (erase (start p)) (attempts r.service.log) = some (erase r.service.final) ∧
    remaining (erase r.service.final) = r.service.residual.length :=
  role_prefix (List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 _ mem)

/-- Leftover credit cannot be spent on another role or a later action. -/
theorem residual_cost (xs : List Service) :
    (xs.map spent).sum + (xs.map fun s => charge s.residual).sum ≤ (xs.map allowance).sum := by
  induction xs with
  | nil => simp
  | cons s ss ih =>
    have h : spent s + charge s.residual ≤ allowance s :=
      (deadline s.observed s.paid s.aligned).1
    simp only [List.map_cons, List.sum_cons]
    omega

def inFlight (x : Counts Nat) (d : Dependency Nat) : Bool :=
  decide (d.requires.index < x d.requires.lane ∧ x d.event.lane ≤ d.event.index)

def outstanding (bs : List Beat) (xs : List Nat) : List (Dependency Nat) :=
  (graph bs).edges.filter (inFlight (counts xs))

/-- Each produced occurrence has exactly two possible dispositions. -/
theorem pending_iff {bs xs d} (sent : d ∈ (graph bs).edges)
    (done : d.requires.index < counts xs d.requires.lane) :
    d ∈ outstanding bs xs ↔ ¬ d.event.index < counts xs d.event.lane := by
  simp [outstanding,inFlight,sent,done]

end Koto.Port.Cut
