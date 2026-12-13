import Collect
import PlayerEarly
import PlayerLate
import ModeratorEarly
import ModeratorLate

namespace Koto.Link.Buffered.Resize.Comparison.Ballot
open QueuedReplacement.Contexts
open RoleGuard (Code lower execute)

/-- A player sends two answers to a moderator through one slot.
Each role releases one buffer. Vary only when it does so. -/
inductive Order where
  | playerFirst | moderatorFirst | bothLate
  deriving DecidableEq

private def player (o : Order) : Endpoint :=
  if o = .playerFirst then
    ⟨Branch.embed PlayerEarly.Koto.Certificate.program,PlayerEarly.Koto.Certificate.initial,[1,1]⟩
  else
    ⟨Branch.embed PlayerLate.Koto.Certificate.program,PlayerLate.Koto.Certificate.initial,[1,1]⟩

private def moderator (o : Order) : Endpoint :=
  if o = .moderatorFirst then
    ⟨Branch.embed ModeratorEarly.Koto.Certificate.program,ModeratorEarly.Koto.Certificate.initial,[0,0]⟩
  else
    ⟨Branch.embed ModeratorLate.Koto.Certificate.program,ModeratorLate.Koto.Certificate.initial,[0,0]⟩

private def roles (o : Order) : Network 2 :=
  fun i => if i = 0 then player o else moderator o

private def history (o : Order) (b : Fin 2) : List Turn :=
  let a := Turn.localAction 0
  let m := Turn.localAction 1
  let first := [Turn.send 0 1 (.bool true)]
  let second := [Turn.send 0 1 (.bool false)]
  let earlyA := if o = .playerFirst then [a] else []
  let lateA := if o = .playerFirst then [] else [a]
  let earlyM := if o = .moderatorFirst then [m] else []
  let lateM := if o = .moderatorFirst then [] else [m]
  let take := [Turn.recv 0 1 (.bool true)]
  let finish := [Turn.recv 0 1 (.bool false),m]
  if b = 0 then earlyM ++ earlyA ++ first ++ take ++ lateM ++ second ++ finish ++ lateA ++ [a]
  else earlyA ++ first ++ earlyM ++ take ++ second ++ lateA ++ [a] ++ lateM ++ finish

private def oneSlot : Capacity := fun _ => 1

def room (o : Order) : Layout 2 oneSlot where
  room := ⟨roles o,empty⟩
  base := fun _ => 0
  history := history o
  reached := ⟨_,[],.nil⟩
  checked := by cases o <;> decide

theorem typed (o : Order) (i : Fin 2) :
    Branch.check ((roles o) i).program ((roles o) i).state = some closed := by
  revert i
  cases o <;> decide

private def probe (a b : Order) (d : Domain 2) :=
  (compare (room a) (room b) d).map fun w => (w.lane,w.width,w.lower 0,w.lower 1)

private def shared (a b : Order) := probe a b (common (room a) (room b))

/-- Same terminal counts, three different pairs of report sets.
Sharing a decision without a room identifier is not transitive. -/
theorem overlap :
    probe .playerFirst .moderatorFirst (window (some fun _ => 4)) = some ((0,1),2,2,0) ∧
    shared .playerFirst .moderatorFirst = none ∧
    shared .playerFirst .bothLate = none ∧
    shared .moderatorFirst .bothLate = some ((0,1),2,1,1) := by
  decide +kernel

theorem increasing :
    compatible (room .playerFirst) (room .moderatorFirst) = true ∧
    compatible (room .moderatorFirst) (room .playerFirst) = true := by
  decide +kernel

private def growth := Reports.onRoute oneSlot (0,1) 2
private def tests := clauses (room .playerFirst) (room .moderatorFirst) (fun _ => 4) growth

private theorem bounded (o : Order) {x} (seen : (room o).Observed x) :
    Lifetime.Causal.Below x (fun _ => 4) := by
  obtain ⟨w,_,path,rfl⟩ := seen
  have top := Reports.position_bound path (room o).base _ (room o).checked
  have four : ∀ i, Reports.positions (room o).base ((room o).history i) i = 4 := by
    cases o <;> decide
  exact fun i => (four i) ▸ top i

/-- The same branch tree serves every snapshot of either ballot.
Its successful tests and failed tests match direct short circuiting. -/
theorem shared_guard (o : Order) (which : o = .playerFirst ∨ o = .moderatorFirst)
    {x} (seen : (room o).Observed x) :
    execute x (lower tests) = RoleGuard.direct x tests ∧
      ((execute x (lower tests)).1 = true ↔ (room o).permits x growth) := by
  have bound := bounded o seen
  obtain ⟨same,value⟩ := compiled (room .playerFirst) (room .moderatorFirst) bound growth
  refine ⟨same,value.trans ?_⟩
  rcases which with rfl | rfl
  · exact ⟨And.left,fun yes => ⟨yes,(compatible_iff ..).mp increasing.1 _ seen growth yes⟩⟩
  · exact ⟨And.right,fun yes => ⟨(compatible_iff ..).mp increasing.2 _ seen growth yes,yes⟩⟩

private def point (a b : Nat) : Point 2 := fun i => if i = 0 then a else b

/-- Before the moderator moves, the player can reach at most
two turns. A third would have to put two messages in one slot. -/
private theorem waiting (o : Order) {x} (seen : (room o).Observed x) (zero : x 1 = 0) :
    x 0 ≤ 2 := by
  have bound : Lifetime.Causal.Below x (point 4 0) := by
    intro i
    have cases : i = 0 ∨ i = 1 := by omega
    rcases cases with rfl | rfl
    · exact bounded o seen 0
    · exact Nat.le_of_eq zero
  obtain ⟨y,hit,le⟩ := (room o).snapshots.covers seen bound
  have stop : ((room o).snapshots.best (point 4 0)).all (fun z => decide (z 0 ≤ 2)) = true := by
    cases o <;> decide +kernel
  rw [hit] at stop
  exact Nat.le_trans (le 0) (of_decide_eq_true stop)

private def rows (o : Order) :=
  let p := room o
  Reports.receiverRows oneSlot growth p.base p.room p.history

private def beyond (rs : List (Point 2)) (i : Fin 2) :=
  rs.foldl (fun k r => max k (r i + 1)) 0

/-- First exclude all rows with the largest moderator count.
Then check only the moderator against the remaining rows. Exactness
of this two-test specialization needs the reachable-cut argument below. -/
def code : Code 2 :=
  let rs := rows .playerFirst ++ rows .moderatorFirst
  let high := beyond rs 1
  let split := beyond (rs.filter fun r => r 1 + 1 == high) 0
  let low := beyond (rs.filter fun r => decide (split ≤ r 0)) 1
  let test := fun k => Code.branch 1 k (.done true) (.done false)
  .branch 0 split (test low) (test high)

private theorem shape :
    code = .branch 0 2 (.branch 1 1 (.done true) (.done false))
      (.branch 1 2 (.done true) (.done false)) := by rfl

theorem two_tests (o : Order) (which : o = .playerFirst ∨ o = .moderatorFirst)
    {x} (seen : (room o).Observed x) :
    (execute x code).2.length = 2 ∧
      ((execute x code).1 = true ↔ (room o).permits x growth) := by
  have blocked := waiting o seen
  have formula : tests = [[(0,3),(1,1)],[(0,2),(1,2)]] := by decide +kernel
  rw [← (shared_guard o which seen).2,formula,shape]
  by_cases a : 2 ≤ x 0 <;> by_cases b : 1 ≤ x 1 <;>
    by_cases c : 2 ≤ x 1 <;> by_cases d : 3 ≤ x 0 <;>
    simp [lower,RoleGuard.lowerClause,execute,a,b,c,d] <;> omega

/-- No decision based on one role's count works on both rooms. -/
theorem necessary (i : Fin 2) (f : Nat → Bool) :
    ¬∀ o, o = Order.playerFirst ∨ o = .moderatorFirst → ∀ x,
      (room o).Observed x → (f (x i) = true ↔ (room o).permits x growth) := by
  intro answers
  have bit {o x} (which : o = Order.playerFirst ∨ o = .moderatorFirst)
      (seen : (room o).Observed x) : f (x i) = (execute x code).1 := by
    exact Bool.eq_iff_iff.mpr ((answers o which x seen).trans (two_tests o which seen).2.symm)
  have sample (o : Order) (w : List Turn) (ok : accepts oneSlot (room o).room w = true) :
      (room o).Observed (Reports.positions (room o).base w) := ⟨_,_,checked_run ok,rfl⟩
  have hit := bit (Or.inl rfl) (sample .playerFirst
    [.localAction 0,.send 0 1 (.bool true),.recv 0 1 (.bool true)] (by decide))
  have first := bit (Or.inl rfl) (sample .playerFirst
    [.localAction 0,.send 0 1 (.bool true)] (by decide))
  have second := bit (Or.inr rfl) (sample .moderatorFirst
    [.send 0 1 (.bool true),.localAction 1] (by decide))
  rw [shape] at first second hit
  have cases : i = 0 ∨ i = 1 := by omega
  rcases cases with rfl | rfl
  · change f 2 = true at hit
    change f 2 = false at first
    exact Bool.noConfusion (first.symm.trans hit)
  · change f 1 = true at hit
    change f 1 = false at second
    exact Bool.noConfusion (second.symm.trans hit)

#koto_audit two_tests
#koto_audit necessary
#koto_audit typed
#koto_audit overlap
#koto_audit increasing
#koto_audit shared_guard

/-- Both readings refer to this ballot. Order means order of sampling
at the roles, regardless of when their reports arrive. -/
inductive ReadOrder where
  | independent | playerThenModerator | moderatorThenPlayer
  deriving DecidableEq

inductive Send where
  | neither | player | moderator | both
  deriving DecidableEq

def Send.mask : Send → Mask 2
  | .neither => fun _ => false
  | .player => fun i => i == 0
  | .moderator => fun i => i == 1
  | .both => fun _ => true

def sample (o : Order) (how : ReadOrder) : Source 2 oneSlot :=
  let p := room o
  ⟨p,match how with
    | .independent => Collection.loose p Send.both.mask
    | .playerThenModerator => Collection.ordered p [Send.player.mask, Send.moderator.mask]
    | .moderatorThenPlayer => Collection.ordered p [Send.moderator.mask, Send.player.mask]⟩

private def versions (how : ReadOrder) :=
  [sample .playerFirst how, sample .bothLate how]

private def candidates : List (ReadOrder × Send) :=
  let order := [ReadOrder.independent, .moderatorThenPlayer, .playerThenModerator]
  [Send.neither, .player, .moderator, .both].flatMap fun m => order.map (·,m)

private def admissible (choice : ReadOrder × Send) :=
  Plan.uniform (versions choice.1) choice.2.mask

private def selected := candidates.find? admissible

private def retire := Reports.onRoute oneSlot (0,1) 0

private def projected (next : Capacity) := selected.map fun (how,m) =>
  Plan.tests (versions how) next m.mask (fun _ => 4)

private def conflict (how : ReadOrder) (a b : Order) :=
  probe a b ((sample a how).samples.domain.inter (sample b how).samples.domain)

/-- For A and C only the player-first samples work. With this
order, suppressing the player's report preserves every width decision. -/
theorem choices :
    candidates.filter admissible =
      [(.playerThenModerator,.moderator),(.playerThenModerator,.both)] ∧
    selected = some (.playerThenModerator,.moderator) := by
  decide +kernel

/-- Reversing the reads makes the same report require opposite
answers. For A and B neither sequential order recovers the joint cut. -/
theorem ambiguous :
    conflict .independent .playerFirst .bothLate = some ((0,1),2,2,0) ∧
    conflict .moderatorThenPlayer .playerFirst .bothLate = some ((0,1),2,2,0) ∧
    conflict .playerThenModerator .playerFirst .bothLate = none ∧
    conflict .playerThenModerator .playerFirst .moderatorFirst = some ((0,1),2,1,1) ∧
    conflict .moderatorThenPlayer .playerFirst .moderatorFirst = some ((0,1),2,2,0) := by
  decide +kernel

theorem thresholds : projected growth = some [[(1,1)]] ∧ projected retire = some [[(1,3)]] := by
  unfold projected
  rw [choices.2]
  decide +kernel

private theorem threshold {next k} (cs : projected next = some [[(1,k)]])
    {s} (mem : s ∈ versions .playerThenModerator) {x}
    (valid : s.samples.domain.admits x) :
    k ≤ x 1 ↔ s.layout.permits x next := by
  have chosen := List.find?_some choices.2
  change Plan.uniform (versions .playerThenModerator) Send.moderator.mask = true at chosen
  have checked := (Plan.uniform_iff ..).mp chosen next
  have le : Lifetime.Causal.Below x (fun _ => 4) := by
    have four : s.layout.top = fun _ => 4 := by
      simp [versions] at mem
      rcases mem with rfl|rfl <;> funext i <;> revert i <;> decide
    exact four ▸ s.samples.bound valid
  rw [projected,choices.2,Option.map_some,Option.some.injEq] at cs
  dsimp only at cs
  have proof := (Plan.compiled checked mem valid le).2
  rw [cs,RoleGuard.zero_overhead,RoleGuard.direct_value] at proof
  simpa [Reports.permits,show keep Send.moderator.mask x 1 = x 1 from rfl] using proof

theorem one_read {s} (mem : s ∈ versions .playerThenModerator) {x}
    (valid : s.samples.domain.admits x) :
    (1 ≤ x 1 ↔ s.layout.permits x growth) ∧ (3 ≤ x 1 ↔ s.layout.permits x retire) :=
  ⟨threshold thresholds.1 mem valid,threshold thresholds.2 mem valid⟩

#koto_audit choices
#koto_audit ambiguous
#koto_audit thresholds
#koto_audit one_read

/-- Omit unreachable cells. Present cells record whether every
compatible state allows the proposed width. -/
private def predict (s : Source 2 oneSlot) (next : Capacity) (x : Point 2) : Option Bool :=
  if (s.samples.domain.best x).any (fun y => decide (∀ i, y i = x i)) then
    some (Reports.permits (RoleGuard.compile s.layout.top (s.risks next)) x)
  else none

theorem prediction (s : Source 2 oneSlot) (next : Capacity) (x : Point 2) (b : Bool) :
    predict s next x = some b ↔ s.samples.domain.admits x ∧
      (b = true ↔ s.layout.permits x next) := by
  have agrees : (s.samples.domain.best x).any (fun y => decide (∀ i, y i = x i)) = true ↔
      s.samples.domain.admits x := by
    rw [s.samples.domain.member]
    cases s.samples.domain.best x <;> simp [funext_iff]
  unfold predict
  split
  · rename_i matchReport
    have ok := agrees.mp matchReport
    rw [Option.some.injEq,and_iff_right ok,s.local_iff _ ok,
      ← RoleGuard.compile_iff (s.samples.bound ok),Bool.eq_iff_iff]
    exact iff_comm
  · rename_i absent
    simp [mt agrees.mpr absent]

#koto_audit prediction

private def entries (s : Source 2 oneSlot) : String :=
  let cells := (List.range 5).flatMap fun a =>
    (List.range 5).filterMap fun b => do
      let up ← predict s growth (point a b)
      let down ← predict s retire (point a b)
      pure ("{" ++ s!"{a},{b}" ++ "}: {" ++ s!"{up},{down}" ++ "},\n")
  "decisions{\n" ++ String.join cells ++ "},\n"

private def fixture (o : Order) :=
  "{\nindependent: " ++ entries (sample o .independent) ++
  "playerFirst: " ++ entries (sample o .playerThenModerator) ++
  "moderatorFirst: " ++ entries (sample o .moderatorThenPlayer) ++ "},\n"

/-- What the moderator sends before learning the requested width. -/
inductive Progress where
  | waiting | firstReceived | bothReceived
  deriving DecidableEq

def report (m : Nat) : Progress :=
  if 3 ≤ m then .bothReceived else if 1 ≤ m then .firstReceived else .waiting

def allows : Progress → Nat → Bool
  | .waiting, w => w == 1
  | .firstReceived, w => w != 0
  | .bothReceived, _ => true

private theorem relevant {s} (mem : s ∈ versions .playerThenModerator) {x}
    (valid : s.samples.domain.admits x) (next : Capacity) :
    s.layout.permits x next ↔
      ¬Reject (s.layout.table s.samples.domain 0 1 (index oneSlot 0 1 (next (0,1)))) x := by
  have idle : ∀ a b : Fin 2, ∀ k : Width oneSlot a b,
      (a ≠ 0 ∨ b ≠ 1) → (s.layout.table s.samples.domain a b k).isNone = true := by
    simp [versions] at mem
    rcases mem with rfl|rfl <;> decide +kernel
  rw [lookup s.layout valid]
  refine ⟨fun clear => clear 0 1,?_⟩
  intro clear a b
  by_cases lane : a = 0 ∧ b = 1
  · rcases lane with ⟨rfl,rfl⟩
    exact clear
  · have no := Option.isNone_iff_eq_none.mp
      (idle a b (index oneSlot a b (next (a,b))) (by omega))
    simp [no,Reject]

theorem report_exact {s} (mem : s ∈ versions .playerThenModerator) {x}
    (valid : s.samples.domain.admits x) (next : Capacity) :
    allows (report (x 1)) (next (0,1)) = true ↔ s.layout.permits x next := by
  rw [relevant mem valid]
  rcases Nat.lt_trichotomy (next (0,1)) 1 with below | same | above
  · have zero : next (0,1) = 0 := by omega
    rw [show next (0,1) = retire (0,1) from zero,← relevant mem valid retire,← (one_read mem valid).2]
    change allows (report (x 1)) 0 = true ↔ 3 ≤ x 1
    by_cases last : 3 ≤ x 1
    · simp [report,last,allows]
    · by_cases first : 1 ≤ x 1 <;> simp [report,last,first,allows]
  · rw [show next (0,1) = oneSlot (0,1) from same,← relevant mem valid oneSlot]
    have yes : s.layout.permits x oneSlot := by
      obtain ⟨_,_,run⟩ := s.layout.reached
      exact fun _ _ path _ =>
        ⟨run_fits path (run_fits run (fun _ => Nat.zero_le _)),fun _ => Iff.rfl,fun _ _ => Iff.rfl⟩
    cases report (x 1) <;> simp [yes,allows,oneSlot]
  · have larger : index oneSlot (0 : Fin 2) 1 (next (0,1)) =
        index oneSlot 0 1 (growth (0,1)) :=
      Fin.ext (Nat.min_eq_right above)
    rw [larger,← relevant mem valid growth,← (one_read mem valid).1]
    have nz : next (0,1) ≠ 0 := by omega
    have ne : next (0,1) ≠ 1 := by omega
    unfold report
    split
    · simp [allows]; omega
    · split <;> simp_all [allows]

/-- Two legal reports can share a symbol precisely when they give
the same answer on every request. Retirement and growth separate
every pair of distinct symbols. -/
theorem least {s t} (hs : s ∈ versions .playerThenModerator)
    (ht : t ∈ versions .playerThenModerator) {x y} (hx : s.samples.domain.admits x)
    (hy : t.samples.domain.admits y) :
    report (x 1) = report (y 1) ↔
      ∀ next, s.layout.permits x next ↔ t.layout.permits y next := by
  simp only [← report_exact hs hx,← report_exact ht hy]
  constructor
  · intro eq next
    rw [eq]
  · intro same
    have separates : ∀ a b : Progress,
        (allows a 0 = true ↔ allows b 0 = true) →
        (allows a 2 = true ↔ allows b 2 = true) → a = b := by
      intro a b
      cases a <;> cases b <;> decide
    exact separates _ _ (same retire) (same growth)

theorem three (stage : Progress) :
    let s := sample .playerFirst .playerThenModerator
    ∃ w u x, Run oneSlot s.layout.room w u ∧ s.samples.reads w x ∧ report (x 1) = stage := by
  let s := sample .playerFirst .playerThenModerator
  have witness : ∀ a : Progress, ∃ k : Fin 5,
      (predict s growth (point 0 k)).isSome = true ∧ report k = a := by
    unfold s
    intro a
    cases a <;> decide +kernel
  obtain ⟨k,h,eq⟩ := witness stage
  obtain ⟨b,hit⟩ := Option.isSome_iff_exists.mp h
  obtain ⟨w,u,run,seen⟩ := s.samples.possible ((prediction s growth _ b).mp hit).1
  exact ⟨w,u,point 0 k,run,seen,eq⟩

#koto_audit report_exact
#koto_audit least
#koto_audit three

/-- Emit the checked tree as nested Go conditionals for replay. -/
private def go : Code 2 → String
  | .done b => s!"return {b}\n"
  | .branch i k yes no =>
    s!"if x[{i.val}] >= {k} " ++ "{\n" ++ go yes ++ "}\n" ++ go no

def emit : IO Unit := do
  let some [[(1,up)]] := projected growth | throw (IO.userError "expected a growth threshold")
  let some [[(1,down)]] := projected retire | throw (IO.userError "expected a retirement threshold")
  let header := "// Code generated by the ballot example. DO NOT EDIT.\n\n"
  IO.FS.writeFile "predictions_test.go" (header ++ "package resize_test\n\n" ++
    "var predictions = [3]samples{\n" ++ fixture .playerFirst ++ fixture .moderatorFirst ++
    fixture .bothLate ++ "}\n")
  IO.FS.writeFile "guard.go" (header ++
    "package resize\n\nfunc CanGrow(x [2]int) bool {\n" ++ go code ++ "}\n\n" ++
    "type Progress uint8\n\nconst (waiting Progress = iota\nfirstReceived\nbothReceived\n)\n\n" ++
    "func ModeratorReport(steps int) Progress {\n" ++
    s!"if steps >= {down} " ++ "{ return bothReceived }\n" ++
    s!"if steps >= {up} " ++ "{ return firstReceived }\nreturn waiting\n}\n\n" ++
    "func (p Progress) Allows(width uint) bool {\n" ++
    "return width == 1 || p == bothReceived || (p == firstReceived && width > 0)\n}\n")

end Koto.Link.Buffered.Resize.Comparison.Ballot

def main := Koto.Link.Buffered.Resize.Comparison.Ballot.emit
