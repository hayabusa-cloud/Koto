import Attendance
import OrderTables
import Invitations
import Delay
import Open
import Replan

/-! A site sees two table votes. Before anyone knows which revision will
be requested, each site must decide what information to keep. -/
namespace Koto.Regions
open Link Link.Buffered Link.QueuedReplacement ReportTable
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

private def candidate (relax : Bool) : Endpoint :=
  if relax then ⟨Open.Koto.BranchCertificate.program,Open.Koto.BranchCertificate.initial,routes⟩
  else ⟨Delay.Koto.BranchCertificate.program,Delay.Koto.BranchCertificate.initial,routes⟩

def modes := [false,true]
def ballots : List Votes := [0,1,2,3]

def answer (relax : Bool) (a b : Votes) :=
  (distinguish (inbox a b) original (candidate relax)).isNone

theorem exact_answer (relax : Bool) (a b : Votes) :
    answer relax a b = true ↔ Equivalent (inbox a b) original (candidate relax) := by
  rw [← indistinguishable_iff,answer,Option.isNone_iff_eq_none]

/-- Derive the table from open role comparison. The simpler rule below
serves only as a specification and a way to check the compiled data. -/
def code := lower answer modes ballots
private def contract (relax : Bool) (a b : Votes) :=
  ((a == 3 && b == 3) == (relax && a != 0 && b != 0))

theorem implements : answer = contract := by
  funext c a b
  exact (show ∀ i x y, answer i x y = contract i x y by decide) c a b

theorem minimal : ReportKernel.Least (task answer) empty (ReportKernel.ker (label answer modes ballots)) :=
  least answer modes ballots (by decide) (by decide)

theorem layout :
    code.left = #[0,1,1,2] ∧ code.right = #[0,1,1,2] ∧ code.answers.size = 2 ∧
    (lower answer [false] ballots).left = #[0,0,0,1] ∧
    (lower answer [false] ballots).right = #[0,0,0,1] := by
  unfold code
  rw [implements]
  decide

/-- The same progress at every sender can require opposite decisions.
Even both original full-attendance bits can be insufficient for Open. -/
theorem missing :
    (∀ i, (inbox 0 1 i).length = (inbox 1 1 i).length) ∧
    label answer [false] ballots false 0 = label answer [false] ballots false 1 ∧
    answer true 0 1 ≠ answer true 1 1 := by
  rw [implements]
  refine ⟨?_,by decide⟩
  rintro (_|_|_|_|_|i) <;> rfl

/-- Keeping both verdicts centrally suffices for the original partnering
but cannot restore the two regional reports for arbitrary new partners. -/
def saved (a b : Votes) := (answer false a b,answer true a b)

theorem cannot_split :
    ¬ ∃ move : Bool × Bool → Nat × Nat, ∀ a b,
      move (saved a b) = (label answer modes ballots false a,label answer modes ballots true b) := by
  rw [split_iff answer modes ballots saved (by decide) (by decide)]
  intro reuse
  unfold saved at reuse
  rw [implements] at reuse
  exact (by decide : contract false 0 3 ≠ contract false 3 3) (reuse 0 0 3 0 (by decide) false 3).1

private def patternOf (i : Fin 3) : Votes := if i.val = 2 then 3 else ⟨i.val,by omega⟩

/-- Any record sufficient for a later split distinguishes at least nine
cases. Storing the pair of reports attains this bound. -/
theorem nine {Y : Type} (history : Votes → Votes → Y) (reuse : Reusable answer history)
    (a b x y : Fin 3)
    (eq : history (patternOf a) (patternOf b) = history (patternOf x) (patternOf y)) :
    a = x ∧ b = y := by
  have rank : ∀ i (z : Fin 3), label answer modes ballots i (patternOf z) = z.val := by
    rw [implements]
    decide
  obtain ⟨move,h⟩ := (split_iff answer modes ballots history (by decide) (by decide)).mpr reuse
  have labels := congrArg move eq
  rw [h,h,rank,rank,rank,rank] at labels
  exact ⟨Fin.ext (congrArg Prod.fst labels),Fin.ext (congrArg Prod.snd labels)⟩

/-- There are three possible pairs of answers. Imagine two services
each retaining one of them. An arbitrary function of the answers may
be requested later. The missing fourth corner does not harm synthesis. -/
private def outcome (i : Fin 3) : Bool × Bool := (i != 0,i != 1)

theorem outcomes :
    (∀ a b, ∃ i, saved a b = outcome i) ∧ (∀ i, ∃ a b, saved a b = outcome i) := by
  unfold saved
  rw [implements]
  decide

private def records : ReportSpace.Space Bool Bool (Fin 3) Unit :=
  ⟨fun i side => if side then (outcome i).2 else (outcome i).1,fun _ => (),by decide⟩

private def bits : ReportKernel.Domain Bool := ⟨[false,true],by decide⟩
private def three : ReportKernel.Domain (Fin 3) := ⟨[0,1,2],by decide⟩

theorem every_decision :
    ∀ (Z : Type) (f : Fin 3 → Z), ∃ r,
      ReportKernel.Least (ReportSpace.request records f) (ReportKernel.ker fun _ _ => ()) r := by
  rw [← ReportSpace.checkSpace_iff records bits bits three]
  decide

/-- Restrict attention to rounds in which each region has a ready table.
Only opposite verdicts remain. Either service alone can decide which. -/
private def opposed : ReportSpace.Space Bool Bool (Fin 2) Unit :=
  ⟨fun i => records.read ⟨i.val,by omega⟩,fun _ => (),by decide⟩

theorem restriction :
    (∀ a b : Votes, (a ≠ 0 ∧ b ≠ 0) ↔ ∃ i : Fin 2, saved a b = outcome ⟨i.val,by omega⟩) ∧
    ¬ (∀ (Z : Type) (f : Fin 2 → Z), ∃ r,
      ReportKernel.Least (ReportSpace.request opposed f) (ReportKernel.ker fun _ _ => ()) r) := by
  unfold saved
  rw [implements,← ReportSpace.checkSpace_iff opposed bits bits ⟨[0,1],by decide⟩]
  decide

def lookup (relax : Bool) (a b : Votes) : Option Bool := do
  let i ← code.left[a.val]?
  let j ← code.right[b.val]?
  let mode ← code.answers[relax.toNat]?
  let line ← mode[i]?
  line[j]?

theorem executes (c : Bool) (a b : Votes) :
    lookup c a b = some true ↔ Equivalent (inbox a b) original (candidate c) := by
  have request : modes[c.toNat]? = some c := by cases c <;> rfl
  have address : ∀ x : Votes, ballots[x.val]? = some x := by decide
  have h : ReportTable.Runs code c.toNat a.val b.val (label answer modes ballots false a)
      (label answer modes ballots true b) (answer c a b) :=
    zero_overhead answer modes ballots request (address a) (address b)
  rw [← exact_answer]
  unfold lookup
  simp only [h.left,h.right]
  exact (congrArg (· = some true) h.decision).to_iff.trans ⟨Option.some.inj,congrArg some⟩

/-- Apply the result at a held referee in any surrounding room. The
reports summarize committed prefixes. Peers keep their endpoints. -/
theorem placement {n} (s : Room n) (r : Fin n) (old next : Capacity) (c : Bool) (a b : Votes)
    (held : s.roles r = original) (fits : Fits old s.queues)
    (heads : ∀ j, (inbox a b j).IsPrefix (s.queues (j,r))) (pass : lookup c a b = some true) :
    Fits next s.queues ∧ RoleGuard.Preserves old next s
      ⟨replaceRole s.roles r (candidate c),s.queues⟩ ↔
        ∀ route, (∀ u, Reachable old s u → (u.queues route).length ≤ next route) ∧
          (UnderPressure old s route → next route ≤ old route) := by
  apply RoleGuard.placement_iff fits
  intro i
  by_cases eq : i = r
  · subst i
    simp only [replaceRole,ite_true,held]
    exact more_information heads ((executes c a b).mp pass)
  · simp only [replaceRole,ite_eq_right eq]
    exact fun _ => rfl

private def readVotes (a b : Votes) : List Turn :=
  [1,2,3,4].map fun i => .recv i 0 (.bool (tableBit a b i))

private theorem canRead {n : Nat} (s : Room (n+5)) (old : Capacity) (a b : Votes)
    (held : s.roles 0 = original) (heads : ∀ j, inbox a b j <+: s.queues (j,0)) :
    accepts old s (readVotes a b) = true := by
  simp only [accepts,Bool.and_eq_true,List.all_eq_true]
  refine ⟨⟨?_,?_⟩,?_⟩
  · simp [readVotes,Turn.legal] <;> omega
  · have q (i : Nat) (hi : i ∈ [1,2,3,4]) :
        ∃ t, s.queues (i,0) = .bool (tableBit a b i) :: t := by
      have bit : ∀ x y, ∀ j ∈ [1,2,3,4], inbox x y j = [.bool (tableBit x y j)] := by decide
      obtain ⟨t,eq⟩ := heads i
      rw [bit a b i hi] at eq
      exact ⟨t,eq.symm⟩
    obtain ⟨_,h₁⟩ := q 1 (by decide)
    obtain ⟨_,h₂⟩ := q 2 (by decide)
    obtain ⟨_,h₃⟩ := q 3 (by decide)
    obtain ⟨_,h₄⟩ := q 4 (by decide)
    simp [readVotes,drain,drive,Turn.request,serve,h₁,h₂,h₃,h₄]
  · intro i _
    by_cases hi : i = 0
    · subst i
      rw [held]
      exact (show ∀ x y, (replayPorts original (localWord 0 (readVotes x y))).isSome = true by decide) a b
    · have ne : i.val ≠ 0 := fun h => hi (Fin.ext h)
      simp [localWord,readVotes,Turn.view,Turn.actor,ne,replayPorts]

def revised {n : Nat} (s : Room (n+5)) (c : Bool) : Room (n+5) :=
  ⟨replaceRole s.roles 0 (candidate c),s.queues⟩

/-- The old room can always take the four votes. Its next offer
already distinguishes every rejected revision, even if queues are resized. -/
private theorem forced {n : Nat} (s : Room (n+5)) {c : Bool} {a b : Votes} {old next : Capacity}
    (held : s.roles 0 = original) (heads : ∀ j, inbox a b j <+: s.queues (j,0))
    (same : RoleGuard.Preserves old next s (revised s c)) : lookup c a b = some true := by
  have compare : ∀ m x y,
      ((replayPorts original (localWord 0 (readVotes x y))).map Endpoint.offer =
       (replayPorts (candidate m) (localWord 0 (readVotes x y))).map Endpoint.offer) ↔
      contract m x y = true := by decide
  have oldRun := checked_run (canRead s old a b held heads)
  obtain ⟨_,newRun,_,agree⟩ := (same _).1 oldRun
  have left := ((run_iff ..).mp oldRun).2.2 0
  have right := ((run_iff ..).mp newRun).2.2 0
  rw [held] at left
  rw [show (revised s c).roles 0 = candidate c by simp [revised,replaceRole]] at right
  rw [executes,← exact_answer,implements,← compare]
  simp only [Fin.val_zero] at left right
  rw [left,right]
  exact congrArg some (congrArg View.offer (agree 0))

/-- For any peers and arbitrary queue tails the lookup and the
capacity inequalities are jointly necessary and sufficient. -/
theorem install_iff {n : Nat} (s : Room (n+5)) (old next : Capacity) (c : Bool) (a b : Votes)
    (held : s.roles 0 = original) (fits : Fits old s.queues)
    (heads : ∀ j, inbox a b j <+: s.queues (j,0)) :
    Fits next s.queues ∧ RoleGuard.Preserves old next s (revised s c) ↔
      lookup c a b = some true ∧
      ∀ r, (∀ u, Reachable old s u → (u.queues r).length ≤ next r) ∧
        (UnderPressure old s r → next r ≤ old r) := by
  have sizes := placement s 0 old next c a b held fits heads
  constructor
  · intro h
    have pass := forced s held heads h.2
    exact ⟨pass,(sizes pass).mp h⟩
  · exact fun h => (sizes h.1).mpr h.2

/-- With no resize, every reachable queue already fits. -/
private theorem same_capacity_iff {n : Nat} (s : Room (n+5)) (cap : Capacity)
    (c : Bool) (a b : Votes) (held : s.roles 0 = original) (fits : Fits cap s.queues)
    (heads : ∀ j, inbox a b j <+: s.queues (j,0)) :
    RoleGuard.Preserves cap cap s (revised s c) ↔ lookup c a b = some true := by
  have guard := install_iff s cap cap c a b held fits heads
  refine ⟨fun h => (guard.mp ⟨fits,h⟩).1,fun h => ?_⟩
  refine (guard.mpr ⟨h,fun r => ⟨?_,fun _ => Nat.le_refl _⟩⟩).2
  rintro _ ⟨_,run⟩
  exact run_fits run fits r

namespace Producers

/-- Delay is judged against the entire held room, including every
endpoint that can still run after the referee is replaced. -/
private theorem safe (x : Roster) :
    RoleGuard.Preserves one one (held x) (revised (held x) false) ↔
      ¬(vote 1 (x 1) = true ∧ vote 2 (x 2) = true ∧
        vote 3 (x 3) = true ∧ vote 4 (x 4) = true) := by
  obtain ⟨_,fits,atRef⟩ := reaches x
  rw [same_capacity_iff _ one false (west x) (east x) atRef fits
    (fun j => by rw [heads]; exact List.prefix_refl _),executes,← exact_answer,implements]
  have eq : ∀ a b c d, contract false (pairVote a b) (pairVote c d) = true ↔
      ¬(a = true ∧ b = true ∧ c = true ∧ d = true) := by decide
  exact eq _ _ _ _

def Silent (m : Fin 16) (d : Bool) : Prop :=
  ∀ room, (∃ x z, x 4 ∈ choices m ∧ Run one (entry x) z room ∧ AtHold z) →
    (d = true ↔ RoleGuard.Preserves one one room (revised room false))

/-- With an admitted pair at the last table, one precomputed bit
settles exactly when a constant decision is correct. Otherwise every
exact decision must distinguish at least two possible rooms. -/
theorem silent_iff (m : Fin 16) (nonempty : m ≠ 0) (d : Bool) :
    Silent m d ↔ d = true ∧ code.skipReports[m.val]? = some true := by
  have live : choices m ≠ [] := mt (eligibility.1 m).mp nonempty
  have both (i : Fin 4) := eligibility.2.2 i
  rw [reads.2,Option.some.injEq,skipReports,Bool.and_eq_true,Bool.not_eq_true',
    List.isEmpty_eq_false_iff,List.all_eq_true]
  constructor
  · intro h
    have atInput (x : Roster) (hx : x 4 ∈ choices m) :=
      (h (held x) ((possible_iff (fun y => y 4 ∈ choices m) _).mpr ⟨x,hx,rfl⟩)).trans (safe x)
    obtain ⟨p,member⟩ := List.exists_mem_of_ne_nil _ live
    have delay : d = true := (atInput (fun t => if t = 4 then p else 0) member).mpr
      (fun a => Bool.false_ne_true ((both 0).2.symm.trans a.1))
    refine ⟨delay,live,fun q hq => ?_⟩
    have reject := (atInput (fun t => if t = 4 then q else 3) hq).mp delay
    rw [Bool.not_eq_true',Bool.eq_false_iff]
    exact fun yes => reject ⟨(both 0).1,(both 1).1,(both 2).1,yes⟩
  · rintro ⟨rfl,_,never⟩ room possible
    obtain ⟨x,hx,rfl⟩ := (possible_iff (fun y => y 4 ∈ choices m) room).mp possible
    rw [safe]
    refine ⟨fun _ votes => ?_,fun _ => rfl⟩
    have no := never (x 4) hx
    simp [votes.2.2.2] at no

#koto_audit silent_iff

end Producers

namespace Invitations
open Producers

def requests (ca : Bool × Votes) := answer ca.1 ca.2

private theorem complete (a b : Votes) :
    (∀ c, requests c a = requests c b) ↔ rank a = rank b := by
  have all : ∀ x y, (∀ c a, answer c a x = answer c a y) ↔ rank x = rank y := by
    rw [implements]
    decide
  rw [← all]
  exact ⟨fun h c a => h (c,a),fun h ca => h ca.1 ca.2⟩

/-- Even a clock and the entire delivery history cannot make a smaller
report work for both referee changes. -/
theorem minimum {T : Type} [DecidableEq T] (m : Policy) (send : Letter → T) :
    Supports m requests send ↔
      ∀ x ∈ (feed m).worlds, ∀ y ∈ (feed m).worlds,
        send (input x) = send (input y) → tag m x = tag m y :=
  principal m requests complete send

theorem vote_alone (m : Policy) :
    Supports m requests (fun i => decide (i.val ≥ 2)) ↔ needsRegistration m = false :=
  registration_iff m requests complete

/-- Three tables are full. With no registration fact, the absent pair can
be imitated by a delayed full pair. A single player can also use the
invitation, so registration alone need not settle the vote. -/
theorem silence :
    receipt (true,0) = none ∧ receipt (true,3) = some true ∧
    answer false 3 (eastVotes (true,0)) ≠ answer false 3 (eastVotes (true,3)) ∧
    input (true,1) = input (true,3) ∧
    answer false 3 (eastVotes (true,1)) ≠ answer false 3 (eastVotes (true,3)) := by
  rw [implements]
  decide

def localVotes (r : Roster) : World := (vote 3 (r 3),r 4)

/-- None of the separating contexts require an invented input.
The first three tables can independently realize either vote. -/
theorem realizes (a : Votes) (x : World) :
    ∃ r, west r = a ∧ localVotes r = x ∧ Reachable one (entry r) (held r) := by
  let r : Roster := fun t =>
    if t = 4 then x.2 else if t = 3 then (if x.1 then 3 else 0)
    else if tableBit a 0 t then 3 else 0
  refine ⟨r,?_,?_,(reaches r).1⟩
  · have law : ∀ z : Votes, pairVote (vote 1 (if tableBit z 0 1 then 3 else 0))
        (vote 2 (if tableBit z 0 2 then 3 else 0)) = z := by decide
    exact law a
  · have law : ∀ t : Bool, vote 3 (if t then 3 else 0) = t := by decide
    exact Prod.ext (law x.1) rfl

def index (a : Votes) : Fin 3 := if a = 3 then 2 else if a = 0 then 0 else 1

def ask (c : Bool) (i : Fin 3) (x : World) :=
  answer c (patternOf i) (eastVotes x)

def notices := tables ask

/-- Use the west symbol already produced by the regional compiler. -/
private theorem west_code (a : Votes) :
    code.left[a.val]? = some (index a).val ∧ ∀ c b, answer c (patternOf (index a)) b = answer c a b := by
  have law : ∀ x : Votes, code.left[x.val]? = some (index x).val ∧
      ∀ c b, answer c (patternOf (index x)) b = answer c x b := by
    unfold code
    rw [implements]
    decide
  exact law a

/-- The two bits at the received address suffice. Equality authorizes
an immediate decision. Different bits require an available fourth
sender. Selecting its vote preserves the exact installation test. -/
theorem execute (m : Policy) (c : Bool) (r : Roster) (allowed : r 4 ∈ choices m) :
    ∃ (w : Nat) (table : Table) (letter : Nat) (cell : Bool → Bool), code.left[(west r).val]? = some w ∧
      notices[m.val]? = some table ∧ table.registration = needsRegistration m ∧
      table.emit (vote 3 (r 3)) (invited (r 4)) = some letter ∧
      (∀ b, table.lookup c w letter b = some (cell b)) ∧
      (cell false = cell true ↔
        Notice.read (feed m) (ask c (index (west r))) (tag m) (tag m (localVotes r)) none =
          some (answer c (west r) (east r))) ∧
      (cell false ≠ cell true → invited (r 4) = true) ∧
      (cell (vote 4 (r 4)) = true ↔ RoleGuard.Preserves one one (held r) (revised (held r) c)) := by
  let i := index (west r)
  let x := localVotes r
  have hx : x ∈ (feed m).worlds := (member ..).mpr allowed
  have sep : Notice.Separates (feed m) (ask c i) (tag m) :=
    separates m (f := answer c (patternOf i)) fun a b eq => (complete a b).mpr eq (c,patternOf i)
  obtain ⟨table,atM,reg,emit,lookup⟩ := compiled ask m x c i
  obtain ⟨left,equal⟩ := west_code (west r)
  have result : ask c i x = answer c (west r) (east r) := equal _ _
  refine ⟨i.val,table,(tag m x).val,plan m (ask c i) (tag m x),left,atM,reg,emit,lookup,
    ?_,wait_invited m _ sep hx,?_⟩
  · rw [← result]
    exact consult_iff m _ sep hx
  · have valid : receipt x = none ∨ receipt x = some (vote 4 (r 4)) := by
      unfold receipt
      split <;> simp [x,localVotes]
    obtain ⟨_,fits,atRef⟩ := reaches r
    rw [branch m _ sep hx _ valid,result,same_capacity_iff _ one c (west r) (east r) atRef fits
      (fun j => by rw [heads]; exact List.prefix_refl _),executes,← exact_answer]

#koto_audit minimum
#koto_audit vote_alone
#koto_audit silence
#koto_audit realizes
#koto_audit execute

end Invitations

/-- The decision task uses only whole-room preservation on reachable
configurations. No open-role comparison appears in its specification. -/
def live : ReportKernel.Task Bool Votes (Bool × Votes × Votes) Bool Bool :=
  ⟨fun w i => if i then w.2.2 else w.2.1, Prod.fst, fun (c,a,b) d =>
    d = true ↔ RoleGuard.Preserves one one (heldRoom a b) (revised (heldRoom a b) c)⟩

theorem live_minimal :
    ReportKernel.Least live ReportTable.empty (ReportKernel.ker (label answer modes ballots)) := by
  suffices live = task answer by rw [this]; exact minimal
  unfold live task
  congr 1
  funext ⟨c,a,b⟩ d
  apply propext
  obtain ⟨_,fits,held,heads⟩ := support a b
  change (d = true ↔ RoleGuard.Preserves one one (heldRoom a b) (revised (heldRoom a b) c)) ↔
    d = answer c a b
  rw [same_capacity_iff _ one c a b held fits heads,executes,← exact_answer]
  cases d <;> cases answer c a b <;> decide

/-- The reservation planner predicts a decision for a fresh roster.
At the hold the sessions must actually contain those four votes. -/
private def pair (a b : Bool) : Votes :=
  if a then (if b then 0 else 1) else (if b then 2 else 3)

def west (x : Reservations.Seats) := pair (x (some 0)) (x (some 1))
def east (x : Reservations.Seats) := pair (x (some 2)) (x none)

theorem delay_iff (x : Reservations.Seats) :
    lookup false (west x) (east x) = some true ↔ ¬ReportMenus.clear x := by
  rw [executes,← exact_answer,implements,Reservations.all_ready]
  obtain ⟨a,b,c,d,rfl⟩ := Reservations.enumerate x
  exact (show ∀ w x y z, let s := Reservations.seats w x y z
      contract false (west s) (east s) = true ↔
        ¬(s none = false ∧ ∀ i, s (some i) = false) by decide) a b c d

theorem reservation_iff {n : Nat} (s : Room (n+5)) (old next : Capacity)
    (pin : Reservations.Slot) (x y z : Reservations.Seats)
    (held : s.roles 0 = original) (fits : Fits old s.queues)
    (heads : ∀ j, let t := Reservations.regroup pin x y z
      inbox (west t) (east t) j <+: s.queues (j,0)) :
    Fits next s.queues ∧ RoleGuard.Preserves old next s (revised s false) ↔
      Reservations.answer pin x y z = some true ∧
      ∀ r, (∀ u, Reachable old s u → (u.queues r).length ≤ next r) ∧
        (UnderPressure old s r → next r ≤ old r) := by
  let t := Reservations.regroup pin x y z
  rw [install_iff s old next false (west t) (east t) held fits heads,delay_iff,Reservations.direct]

open Reservations.Replan in
/-- A definite answer without a fresh vote is exact across all rooms
consistent with the plan. Each room retains its own queue capacities. -/
theorem known_iff (p : Reservations.Replan.Plan) (d : Bool) :
    machine.read p = some (some d) ↔
      ∀ x, Possible p x → ∀ {n : Nat} (s : Room (n+5)) (cap : Capacity),
        s.roles 0 = original → Fits cap s.queues →
        (∀ j, inbox (west x) (east x) j <+: s.queues (j,0)) →
        (d = true ↔ RoleGuard.Preserves cap cap s (revised s false)) := by
  rw [read_eq,Option.some.injEq,verdict]
  constructor
  · intro h x hx n s cap held fits heads
    rw [same_capacity_iff s cap false (west x) (east x) held fits heads,
      delay_iff,← absent_iff,h x hx]
  · intro h x hx
    obtain ⟨_,fits,held,heads⟩ := support (west x) (east x)
    have agree := h x hx (n := 8) (heldRoom (west x) (east x)) one held fits heads
    rw [same_capacity_iff _ one false (west x) (east x) held fits heads,
      delay_iff,← absent_iff] at agree
    exact Bool.eq_iff_iff.mpr agree.symm

open Reservations.Replan in
/-- The table lookup must succeed. Only an unknown verdict needs the fixed owner's vote. -/
theorem replanned_iff {n : Nat} (s : Room (n+5)) (old next : Capacity)
    (p : Reservations.Replan.Plan) (x : Reservations.Seats) (hx : Possible p x)
    (held : s.roles 0 = original) (fits : Fits old s.queues)
    (heads : ∀ j, inbox (west x) (east x) j <+: s.queues (j,0)) :
    Fits next s.queues ∧ RoleGuard.Preserves old next s (revised s false) ↔
      (machine.read p).map (·.getD (x none)) = some true ∧
      ∀ r, (∀ u, Reachable old s u → (u.queues r).length ≤ next r) ∧
        (UnderPressure old s r → next r ≤ old r) := by
  have h : (observe (Reservations.Replan.run p)).getD (x none) = absent x := by
    cases e : observe (Reservations.Replan.run p) with
    | none => exact (reply e hx).symm
    | some b => exact ((verdict p b).mp e x hx).symm
  rw [install_iff s old next false (west x) (east x) held fits heads,delay_iff,read_eq,
    Option.map_some,h,Option.some.injEq,absent_iff]

#koto_audit known_iff
#koto_audit replanned_iff
#koto_audit delay_iff
#koto_audit reservation_iff
#koto_audit live_minimal
#koto_audit install_iff
#koto_audit outcomes
#koto_audit every_decision
#koto_audit restriction
#koto_audit nine
#koto_audit executes
#koto_audit placement
#koto_audit exact_answer
#koto_audit implements
#koto_audit minimal
#koto_audit layout
#koto_audit missing
#koto_audit cannot_split

deriving instance Lean.ToJson for Code
deriving instance Lean.ToJson for Reservations.Tables

def run (args : List String) : IO UInt32 := do
  let [f,d,o,r,a,t,s,five,six,out,plans,machine,producers,notices,attendance,order] := args |
    throw <| IO.userError "expected nine role images, five output paths and two file prefixes"
  for (read,path) in [(Full.main,f),(Delay.main,d),(Open.main,o),
                      (Ready.main,r),(Away.main,a),(Table.main,t),(Short.main,s),
                      (Five.main,five),(Six.main,six)] do
    let status ← read [path]
    if status ≠ 0 then return status
  IO.FS.writeFile out ((Lean.toJson code).compress ++ "\n")
  IO.FS.writeFile plans ((Lean.toJson Reservations.tables).compress ++ "\n")
  IO.FS.writeFile machine ((Lean.toJson Reservations.Replan.machine).compress ++ "\n")
  IO.FS.writeFile producers ((Lean.toJson Producers.code).compress ++ "\n")
  IO.FS.writeFile notices ((Lean.toJson Invitations.notices).compress ++ "\n")
  IO.FS.writeFile (attendance ++ ".json") ((Lean.toJson Attendance.code).compress ++ "\n")
  for (file,layout) in [("-early",Attendance.Layout.early),("-short",.short)] do
    IO.FS.writeFile (attendance ++ file ++ ".json") ((Attendance.manifest layout).compress ++ "\n")
  SixTables.exportRooms order
  SixTables.exportTransfer order
  SixTables.Repeat.exportChanges order
  return 0

end Koto.Regions

def main := Koto.Regions.run
