import Ballot
import Short
import Participation
import Notices

/-! One optional table. Table identities stay fixed across rosters.
In the ten-role room, player indices start at four instead of five. -/
namespace Koto.Regions.Attendance
open Link Link.Buffered Producers Participation
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

inductive Layout where
  | original | early | short
  deriving DecidableEq

def count : Layout → Nat
  | .short => 3
  | _ => 4

def tables (c : Layout) := (List.range (count c)).map (·+1)

def reads : Layout → List Nat
  | .early => (schedule (place 1 [4] [1,2,3])).map Prod.fst
  | c => tables c

def layout (x : Roster) : Layout := if x 4 = 0 then .short else .early

private def referee (c : Layout) : Endpoint :=
  let peers := reads c ++ tables c
  match c with
  | .short => ⟨Short.Koto.BranchCertificate.program,Short.Koto.BranchCertificate.initial,peers⟩
  | _ => ⟨Full.Koto.BranchCertificate.program,Full.Koto.BranchCertificate.initial,peers⟩

def answer (c : Layout) (x : Roster) := if c = .short then false else unanimous x

private def config (c : Layout) : Ballot.Config := ⟨count c,reads c,referee c,answer c⟩

def game (c : Layout) := Ballot.game (config c)
def finalRoom (c : Layout) := Ballot.finalRoom (config c)
def words (c : Layout) := Ballot.words (config c)
def stream (c : Layout) := Ballot.stream (config c)
def ports (c : Layout) := Ballot.ports (config c)

private theorem projects (c : Layout) (x : Roster) : Ballot.Projects (config c) x := by
  cases c <;> rfl

private theorem projections (c : Layout) (x : Roster) :
    ∀ i : Fin (3*count c+1), words c x i = ports c x i :=
  Ballot.projections (projects c x)

open Ballot (returned) in
private theorem referee_checks (c : Layout) (x : Roster) :
    replayPorts (referee c) (Ballot.atRef (config c) (stream c x) (answer c x)) = some (returned (answer c x)) := by
  have all : ∀ a b d e : Bool,
      let y := a && b && d && e
      let check := fun cfg votes out =>
        replayPorts (referee cfg) (Ballot.atRef (config cfg) votes out) = some (returned out)
      check .original [(1,a),(2,b),(3,d),(4,e)] y ∧
      check .early [(1,a),(2,b),(4,e),(3,d)] y ∧
      check .short [(1,a),(2,b),(3,d)] false := by decide
  have h := all (vote 1 (x 1)) (vote 2 (x 2)) (vote 3 (x 3)) (vote 4 (x 4))
  cases c
  · exact h.1
  · exact h.2.1
  · exact h.2.2

theorem realizes (c : Layout) (x : Roster) :
    Support.Realizes one (game c x) (finalRoom c x) (words c x) :=
  Ballot.realizes (c := config c) (x := x) (by cases c <;> decide)
    (by cases c <;> decide) (by cases c <;> decide) (projects c x) (referee_checks c x)

abbrev see := Ballot.see

theorem history_iff (c : Layout) (x : Roster) (p) :
    (∃ w u, Run one (game c x) w u ∧ (localWord 0 w).filterMap see = p) ↔ p <+: stream c x := by
  have h := Support.observed_iff (realizes c x)
    (stopped_of_returns (fun _ => rfl)) ⟨0,by omega⟩ see p
  rw [projections c x ⟨0,by omega⟩] at h
  cases c <;> exact h

theorem all_plays (c : Layout) (x : Roster) {w u}
    (run : Run one (game c x) w u) (stop : Stopped one u) :
    u = finalRoom c x ∧ ∀ i : Fin (3*count c+1), localWord i w = ports c x i := by
  obtain ⟨z,ref,ps⟩ := realizes c x
  obtain ⟨done,eq⟩ := maximal_result run stop ref (stopped_of_returns (fun _ => rfl))
  exact ⟨done,fun i => (eq i).trans ((ps _).trans (projections _ _ _))⟩

#koto_audit history_iff
#koto_audit all_plays

theorem result (x : Roster) : answer (layout x) x = unanimous x := by
  unfold layout
  split
  · rename_i absent
    simp [answer,unanimous,absent,show vote 4 0 = false by decide]
  · rfl

/-- Restore stable player names in a compact room. -/
def name (c : Layout) (i : Nat) := if i ≤ count c then i else i+(4-count c)

def named (c : Layout) : Port → Port
  | .recv i b => .recv (name c i) b
  | .send i b => .send (name c i) b
  | .localAction => .localAction

/-- The referee changes its ports. Every retained player and table
keeps the same peers, directions, bits and local actions. -/
theorem retained (x : Roster) (i : Fin (3*count (layout x)+1)) (other : i.val ≠ 0) :
    name (layout x) i < 13 ∧
      (ports (layout x) x i).map (named (layout x)) = ports .original x (name (layout x) i) := by
  generalize h : layout x = c at i other ⊢
  have eq : answer c x = answer .original x := h ▸ result x
  simp only [ports,Ballot.ports,config,other,eq,ite_false]
  rcases i with ⟨i,hi⟩
  have bounds : 0 < i := Nat.pos_of_ne_zero other
  cases c <;> simp only [count] at hi <;>
    rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|i <;> first | omega |
      simp [count,name,named,Ballot.atTable,Ballot.atPlayer,Ballot.owner,Ballot.readyAt]

#koto_audit retained
#koto_audit result


abbrev Sample := Nat × Bool

def Correct (m : Observer S Sample) : Prop :=
  ∀ x, m.decideOn (stream (layout x) x) = .inr (unanimous x)

private def first : List (Slot Nat) := [(1,.required 0 false),(2,.required 0 false)]
private def last : Slot Nat := (3,.required 1 true)
private def plan := first ++ (4,.optional) :: [last]
private def raw (e : Event Nat) : Sample := (e.1.1,e.2)

/-- Even an occupied table can vote no. Use a single ready player
to witness that case independently of every other table. -/
private def witness (a b c : Bool) (d : Option Bool) : Roster :=
  let pair := fun b => if b then (3 : Pairing) else 1
  fun t => match t with
    | 1 => pair a
    | 2 => pair b
    | 3 => pair c
    | _ => (d.map pair).getD 0

private theorem patterns (a b c d : Bool) :
    let x := witness a b c (some d)
    let y := witness a b c none
    stream (layout x) x = [(1,a),(2,b),(4,d),(3,c)] ∧ unanimous x = (a && (b && (d && (c && true)))) ∧
    stream (layout y) y = [(1,a),(2,b),(3,c)] ∧ unanimous y = (a && (b && false)) := by
  revert a b c d
  decide

theorem covers {w d} (h : Play plan w d) :
    ∃ x, stream (layout x) x = w.map raw ∧ unanimous x = d := by
  cases h with
  | vote _ a ha =>
    cases ha with
    | vote _ b hb =>
      cases hb with
      | vote _ f hf =>
        cases hf with
        | vote _ c hc =>
          cases hc
          exact ⟨_,(patterns a b c f).1,(patterns a b c f).2.1⟩
      | «omit» _ hf =>
        cases hf with
        | vote _ c hc =>
          cases hc
          exact ⟨_,(patterns a b c false).2.2⟩

private theorem exact_of_correct {S : Type} {m : Observer S Sample} (ok : Correct m) :
    Exact (m.on raw) plan := by
  intro w d h
  obtain ⟨x,eq,rfl⟩ := covers h
  rw [Observer.mapped,← eq]
  exact ok x

theorem memory {k} (m : Observer (Fin k) Sample) (ok : Correct m) : 2 ≤ k :=
  block_bound first [4] last [] (m.on raw) (exact_of_correct ok)

theorem alphabet (f : Sample → Bool) (m : Observer S Bool) : ¬ Correct (m.on f) :=
  fun ok => binary_impossible first [last] 4 (f ∘ raw) m (exact_of_correct ok)

def emit (e : Sample) := letter (e.1 == 3) e.2
def monitor := modular 1 3

theorem solves : Correct (monitor.on emit) := by
  have full : ∀ a b c d, (monitor.on emit).decideOn [(1,a),(2,b),(4,d),(3,c)] =
      .inr (a && b && c && d) := by decide
  have short : ∀ a b c, (monitor.on emit).decideOn [(1,a),(2,b),(3,c)] = .inr false := by decide
  intro x
  unfold layout
  split
  · rename_i absent
    rw [← result x,layout,ite_eq_left absent]
    exact short _ _ _
  · exact full _ _ _ _

#koto_audit covers
#koto_audit memory
#koto_audit alphabet
#koto_audit solves

def late (x : Roster) : Layout := if x 4 = 0 then .short else .original

private def feed (order : Roster → Layout) (xs : List Roster) :
    Notice.Feed Roster (List Sample) where
  worlds := xs
  final x := stream (order x) x
  below p q := decide (p <+: q)
  refl _ := decide_eq_true (List.prefix_refl _)
  trans a b := decide_eq_true ((of_decide_eq_true a).trans (of_decide_eq_true b))

/-- A passive observer can use even the entire history and clock,
but receives no registration information. -/
def Solvable (order : Roster → Layout) (xs : List Roster) :=
  ∃ run, Notice.Safe (feed order xs) unanimous (fun _ => ()) run ∧
    Notice.Live (feed order xs) unanimous (fun _ => ()) run

theorem early_order (xs : List Roster) : Solvable layout xs := by
  apply (Notice.solvable_iff ..).mpr
  intro x _ y _ pre _
  exact Sum.inr.inj (((monitor.on emit).persistent (of_decide_eq_true pre) (solves x)).symm.trans
    (solves y))

def absent : Roster := fun t => if t = 4 then 0 else 3
def present : Roster := fun _ => 3

/-- The short room completes after three yes votes. In the late order
an occupied room can still be waiting after exactly those receives. -/
theorem late_order : ¬ Solvable late [absent,present] := by
  intro ok
  have h := (Notice.solvable_iff ..).mp ok
  have eq := h absent (by simp [feed]) present (by simp [feed]) (by decide) rfl
  exact Bool.false_ne_true eq

theorem distinguishes :
    let p := stream .short absent
    (∃ w u, Run one (game .original present) w u ∧ (localWord 0 w).filterMap see = p) ∧
    ¬ (∃ w u, Run one (game .early present) w u ∧ (localWord 0 w).filterMap see = p) ∧
    p.getLast? = (stream .early present).getLast? ∧ unanimous absent ≠ unanimous present := by
  dsimp only
  rw [history_iff,history_iff]
  decide

/-- A verdict on any reachable prefix is already correct. Every
stopped execution has produced a verdict and the promised result. -/
theorem observes (x : Roster) {w u} (run : Run one (game (layout x) x) w u) :
    let events := (localWord 0 w).filterMap see
    let verdict := (monitor.on emit).decideOn events
    (∀ b, verdict = .inr b → b = unanimous x) ∧
    (Stopped one u → verdict = .inr (unanimous x) ∧ u = finalRoom (layout x) x) := by
  intro events verdict
  have pre := (history_iff _ _ events).mp ⟨_,_,run,rfl⟩
  refine ⟨fun b eq => Sum.inr.inj (((monitor.on emit).persistent pre eq).symm.trans (solves x)),?_⟩
  intro stop
  have done := all_plays _ _ run stop
  refine ⟨?_,done.1⟩
  have h : events = stream (layout x) x := by
    unfold events
    rw [done.2 ⟨0,by omega⟩]
    exact (show ∀ c, (ports c x 0).filterMap see = stream c x by intro c; cases c <;> rfl) _
  unfold verdict
  rw [h]
  exact solves x

#koto_audit early_order
#koto_audit late_order
#koto_audit distinguishes
#koto_audit observes

open Resize.Reports in
/-- A finite sequence of authorized capacity changes preserves both
earlier decisions and a way to finish all remaining game operations. -/
theorem live (x : Roster) {base w current u}
    (path : LiveRun one (game (layout x) x) base w current u) :
    let verdict := (monitor.on emit).decideOn ((localWord 0 w).filterMap see)
    (∀ b, verdict = .inr b → b = unanimous x) ∧
    (∃ tail, Run current u tail (finalRoom (layout x) x)) ∧
    (Stopped current u → verdict = .inr (unanimous x) ∧ u = finalRoom (layout x) x) := by
  have fit : Fits one (game (layout x) x).queues := fun _ => Nat.zero_le _
  obtain ⟨run,_,same⟩ := path.preserves fit
  obtain ⟨z,ref,_⟩ := realizes (layout x) x
  have stop : Stopped one (finalRoom (layout x) x) := stopped_of_returns (fun _ => rfl)
  obtain ⟨tail,finish,_⟩ := complete_prefix run ref stop
  have checked := observes x run
  exact ⟨checked.1,⟨tail,((same.2 _ _).mp ⟨finish,stop⟩).1⟩,
    fun done => checked.2 (fun e v st => done e v ((path.enabled fit).mpr st))⟩

#koto_audit live

/-- States 0 and 1 are waiting. States 2 and 3 publish false and true. -/
def encode : Fin 2 ⊕ Bool → Nat
  | .inl q => q.val
  | .inr b => if b then 3 else 2

structure Code where
  labels : Array (Array Nat)
  next : Array (Array Nat)
  deriving Lean.ToJson

def code : Code :=
  ⟨Array.ofFn fun i : Fin 4 => #[ (emit (i.val+1,false)).val, (emit (i.val+1,true)).val ],
   Array.ofFn fun q => Array.ofFn fun e => encode (monitor.step q e)⟩

theorem lookup :
    (∀ (i : Fin 4) (b : Bool),
      (code.labels[i.val]?.bind (·[b.toNat]?)) = some (emit (i.val+1,b)).val) ∧
    (∀ (q : Fin 2) (e : Fin 3),
      (code.next[q.val]?.bind (·[e.val]?)) = some (encode (monitor.step q e))) ∧
    encode (.inl monitor.start) = 0 := by decide

#koto_audit lookup

/-- Link the two layouts to the same compiled sources used in the
proof. Bind table seats explicitly and infer the remaining peers. -/
def manifest (c : Layout) : Lean.Json :=
  Ballot.manifest (if c = .short then "short" else "referee") (tables c) (reads c)

end Koto.Regions.Attendance
