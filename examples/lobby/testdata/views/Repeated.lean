import RepeatRows

/-! Exactly which directed links need a signal? A permissions
budget must work for any finite installation history. The old and
new states are indexed by their actual observer types. -/
namespace Koto.Regions.SixTables.Repeat
open Producers Participation Participation.Order SignalCut Mode
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

variable {V : Type}

structure Network (V : Type) where
  mode : V → Mode
  edge : Edges V

variable (net : Network V)

def graph : Graph V :=
  ⟨net.edge,pin ∘ net.mode,fun i j => forced (net.mode i) (net.mode j)⟩

abbrev Policy := (i j : V) → Cut → Q (net.mode i) → Q (net.mode j)

/-- A negative result even gives the installer the entire cut on
each permitted edge. Our construction uses only one predicate. -/
def Respects (budget : Edges V) (p : Policy net) :=
  ∀ i j, net.edge i j = true → budget i j = false → ∀ k l q, p i j k q = p i j l q

def Preserves (p : Policy net) :=
  ∀ i j, net.edge i j = true → ∀ k d, p i j k (.inr d) = .inr d

def start (m : Mode) : Q m := .inl (machine m).start

inductive At (p : Policy net) (x : Roster) : (i : V) → Cut → Q (net.mode i) → Prop where
  | begin (i) : At p x i .start (start (net.mode i))
  | five {i q} : At p x i .start q →
      At p x i .afterFive (advance (net.mode i) q (5,.optional) x)
  | one {i q} : At p x i .afterFive q →
      At p x i .afterOne (advance (net.mode i) q (required 1) x)
  | change {i j k q} : At p x i k q → net.edge i j = true →
      At p x j k (p i j k q)

def resultOf (m : Mode) (k : Cut) (q : Q m) (x : Roster) :=
  (machine m).run q (events (rest m k) (Guests.of x) x)

def Safe (p : Policy net) :=
  ∀ {x i k q}, At net p x i k q → resultOf (net.mode i) k q x = .inr (win x)

def Feasible (budget : Edges V) :=
  ∃ p : Policy net, Respects net budget p ∧ Preserves net p ∧ Safe net p

def build (f : V → Bool) : Policy net := fun i j k q =>
  move (net.mode i) (f i) (net.mode j) (f j)
    (label (net.mode i) (f i) (net.mode j) (f j) k q) q

/-- Permission to see the cut can depend on the old state. Off
the permitted cells only histories that can actually occur matter. -/
abbrev Access := (i : V) → V → Q (net.mode i) → Bool

def Allows (cells : Access net) (p : Policy net) :=
  ∀ i j, net.edge i j = true → ∀ q, cells i j q = false →
    ∀ {x y k l}, At net p x i k q → At net p y i l q → p i j k q = p i j l q

def project (cells : Access net) : Edges V := fun i j => cells i j (key (net.mode i))

def request (f : V → Bool) : Access net := fun i j q =>
  signals (graph net) f i j && q == key (net.mode i)

private theorem constant (f : V → Bool) {i j} (edge : net.edge i j = true)
    (q) (off : request net f i j q = false) (k l) :
    build net f i j k q = build net f i j l q := by
  change ((net.edge i j && signalOn (net.mode i) (f i) (net.mode j) (f j)) &&
    q == key (net.mode i)) = false at off
  rw [edge,Bool.true_and] at off
  simp [build,label,off]

theorem allows (f : V → Bool) (cells : Access net)
    (ok : Within (signals (graph net) f) (project net cells)) :
    Allows net cells (build net f) := by
  intro i j edge q off _ _ _ _ _ _
  apply constant net f edge q
  apply Bool.eq_false_iff.mpr
  intro on
  obtain ⟨paid,same⟩ := Bool.and_eq_true_iff.mp on
  rw [beq_iff_eq.mp same] at off
  exact Bool.false_ne_true (off.symm.trans (ok i j paid))

theorem respects (f : V → Bool) (budget : Edges V)
    (ok : Within (signals (graph net) f) budget) : Respects net budget (build net f) := by
  intro i j edge off k l q
  apply constant net f edge q
  have blind : signals (graph net) f i j = false :=
    Bool.eq_false_iff.mpr fun paid => Bool.false_ne_true (off.symm.trans (ok i j paid))
  simp [request,blind]

theorem preserves (f : V → Bool) : Preserves net (build net f) :=
  fun _ _ _ _ _ => terminal ..

theorem invariant (f : V → Bool) {x i k q} (h : At net (build net f) x i k q) :
    holds (net.mode i) (f i) k (eligible k x) q = true := by
  induction h with
  | begin j =>
    change holds (net.mode j) (f j) .start true (start _) = true
    cases net.mode j <;> rfl
  | five _ ih => exact first _ _ _ _ ih
  | one _ ih => exact second _ _ _ _ ih
  | change _ _ ih => exact closed _ _ _ _ _ _ _ ih

theorem safe (f : V → Bool) : Safe net (build net f) :=
  fun h => answer _ _ _ _ _ (invariant net f h)

#koto_audit preserves
#koto_audit safe

private def full : Roster := fun _ => 3
private def absent : Roster := fun i => if i ≤ 4 then 3 else 0
private def dissent : Roster := fun i => if i = 2 then 1 else 3

private def afterFive (m : Mode) (x : Roster) :=
  advance m (start m) (5,.optional) x

private def afterOne (m : Mode) (x : Roster) :=
  advance m (afterFive m x) (required 1) x

/-- With no reads yet, winning and dissenting rosters force the
initial state. An installer cannot hide a bit by renaming it. -/
private theorem initial (m : Mode) (q : Q m)
    (a : resultOf m .start q full = .inr (win full))
    (b : resultOf m .start q dissent = .inr (win dissent)) : q = start m := by
  have check : (rows m).all (fun r =>
      !(resultOf m .start r full == .inr (win full) &&
        resultOf m .start r dissent == .inr (win dissent)) || r == start m) = true := by
    cases m <;> decide
  simpa [a,b] using List.all_eq_true.mp check q (covers _ _)

theorem initial_change {p : Policy net} (ok : Safe net p) {i j} (edge : net.edge i j = true) :
    p i j .start (start (net.mode i)) = start (net.mode j) :=
  initial _ _ (ok (.change (.begin i) edge)) (ok (.change (.begin i) edge))

private theorem forward (m : Mode) :
    resultOf m .afterOne (start m) full = .inr (win full) →
      key m = start m ∧ pin m ≠ some false := by
  cases m <;> decide

/-- Thus a path without permission at the initial states preserves
the collision there, even with full disclosure in all other states. -/
private theorem collision {cells : Access net} {p : Policy net}
    (blind : Allows net cells p) (ok : Safe net p) {i}
    (path : Reached (graph net) (project net cells) i) :
    At net p full i .afterOne (start (net.mode i)) := by
  induction path with
  | @source i src =>
    have eq : start (net.mode i) = afterOne (net.mode i) full := by
      change pin (net.mode i) = some true at src
      generalize net.mode i = m at src ⊢
      cases m <;> first | rfl | contradiction
    rw [eq]
    exact .one (.five (.begin i))
  | @step i j _ edge off ih =>
    unfold project at off
    rw [(forward _ (ok ih)).1] at off
    have eq := blind i j edge _ off (At.begin (x := full) i) ih
    rw [← initial_change net ok edge,eq]
    exact .change ih edge

/-- On leaving the modular observer a second pair matters. One yes
from table five and a skipped five followed by a yes from table one
have the same residue. A dissenting vote rules out early acceptance. -/
private theorem exit (m : Mode) (other : m ≠ .residue) (q : Q m)
    (a : resultOf m .afterFive q full = .inr (win full))
    (b : resultOf m .afterFive q dissent = .inr (win dissent))
    (c : resultOf m .afterOne q absent = .inr (win absent)) : False := by
  have bad : (rows m).all (fun r =>
      !(resultOf m .afterFive r full == .inr (win full) &&
        resultOf m .afterFive r dissent == .inr (win dissent) &&
        resultOf m .afterOne r absent == .inr (win absent))) = true := by
    cases m <;> first | contradiction | decide
  simpa [a,b,c] using List.all_eq_true.mp bad q (covers _ _)

theorem necessary {cells : Access net} {p : Policy net}
    (blind : Allows net cells p) (ok : Safe net p) :
    SignalCut.Fits (graph net) (project net cells) := by
  rw [paths]
  constructor
  · intro i j edge mand
    change forced (net.mode i) (net.mode j) = true at mand
    simp only [forced,Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at mand
    cases off : project net cells i j
    case true => rfl
    apply False.elim
    have atFive : At net p full i .afterFive (key (net.mode i)) := by
      have eq : key (net.mode i) = afterFive (net.mode i) full := by rw [mand.1]; rfl
      rw [eq]
      exact .five (.begin i)
    have atOne : At net p absent i .afterOne (key (net.mode i)) := by
      have eq : key (net.mode i) = afterOne (net.mode i) absent := by rw [mand.1]; rfl
      rw [eq]
      exact .one (.five (.begin i))
    apply exit (net.mode j) mand.2 (p i j .afterFive (key (net.mode i)))
    · exact ok (.change atFive edge)
    · rw [show key (net.mode i) = afterFive (net.mode i) dissent by rw [mand.1]; rfl]
      exact ok (.change (.five (.begin i)) edge)
    · rw [blind i j edge _ off atFive atOne]
      exact ok (.change atOne edge)
  · intro i path
    exact (forward _ (ok (collision net blind ok path))).2

/-- Project to exactly one cell per edge. Permissions at every
other old state may be discarded without losing feasibility. -/
theorem selective (cells : Access net) :
    (∃ p, Allows net cells p ∧ Preserves net p ∧ Safe net p) ↔
      SignalCut.Fits (graph net) (project net cells) := by
  constructor
  · rintro ⟨p,respect,_,ok⟩
    exact necessary net respect ok
  · rintro ⟨f,h⟩
    exact ⟨build net f,allows net f _ h,preserves net f,safe net f⟩

/-- Completeness includes arbitrary transfer functions, even those
using the full cut on a paid edge. Sufficiency uses one bit. -/
theorem placement (budget : Edges V) :
    Feasible net budget ↔ SignalCut.Fits (graph net) budget := by
  constructor
  · rintro ⟨p,respect,_,ok⟩
    exact necessary net (cells := fun i j _ => budget i j)
      (fun i j e q off _ _ _ _ _ _ => respect i j e off _ _ q) ok
  · rintro ⟨f,h⟩
    exact ⟨build net f,respects net f _ h,preserves net f,safe net f⟩

theorem optimal [DecidableEq V] (vertices : List V) (all : ∀ i, i ∈ vertices)
    (fees : List (V × V × Nat)) :
    let f := SignalCut.plan (graph net) vertices fees
    let paid := signals (graph net) f
    Feasible net paid ∧ ∀ budget, Feasible net budget → price fees paid ≤ price fees budget := by
  intro f paid
  refine ⟨(placement net _).mpr ⟨f,fun _ _ h => h⟩,fun budget h => ?_⟩
  exact cheapest _ _ vertices all fees ((placement net _).mp h)

#koto_audit selective
#koto_audit placement
#koto_audit optimal

/-- A static charge for allowing a particular state to see the cut.
Prices may differ even between states on the same directed edge. -/
structure Fee where
  src : V
  dst : V
  state : Q (net.mode src)
  amount : Nat

def cost (fees : List (Fee net)) (cells : Access net) :=
  (fees.map fun c => if cells c.src c.dst c.state then c.amount else 0).sum

def rates (fees : List (Fee net)) : List (V × V × Nat) :=
  fees.map fun c => (c.src,c.dst,if c.state == key (net.mode c.src) then c.amount else 0)

private theorem pricing (f : V → Bool) (fees : List (Fee net)) (cells : Access net) :
    cost net fees (request net f) = price (rates net fees) (signals (graph net) f) ∧
    price (rates net fees) (project net cells) ≤ cost net fees cells := by
  induction fees with
  | nil => exact ⟨rfl,Nat.le_refl _⟩
  | cons c fees ih =>
    obtain ⟨i,j,q,w⟩ := c
    simp only [cost,rates,price,List.map_cons,List.sum_cons] at *
    constructor
    · rw [ih.1]
      cases h : signals (graph net) f i j <;> simp [request,h]
    · apply Nat.add_le_add _ ih.2
      by_cases h : q = key (net.mode i)
      · simp [h,project]
      · simp [show (q == key (net.mode i)) = false from beq_eq_false_iff_ne.mpr h]

theorem optimal_cells [DecidableEq V] (vertices : List V) (all : ∀ i, i ∈ vertices)
    (fees : List (Fee net)) :
    let f := SignalCut.plan (graph net) vertices (rates net fees)
    let paid := request net f
    Allows net paid (build net f) ∧ Preserves net (build net f) ∧ Safe net (build net f) ∧
      ∀ cells p, Allows net cells p → Safe net p → cost net fees paid ≤ cost net fees cells := by
  intro f paid
  refine ⟨allows net f paid ?_,preserves net f,safe net f,?_⟩
  · intro i j h
    simp [paid,project,request,h]
  · intro cells p allowed ok
    obtain ⟨exactPrice,lower⟩ := pricing net f fees cells
    rw [show cost net fees paid = _ from exactPrice]
    exact Nat.le_trans (cheapest _ _ vertices all _ (necessary net allowed ok)) lower

#koto_audit optimal_cells

end Koto.Regions.SixTables.Repeat
