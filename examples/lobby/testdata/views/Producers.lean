import Ready
import Away
import Table
import Full
import PortSupport

/-! Derive the possible votes before the first referee receive. -/
namespace Koto.Regions
open Link Link.Buffered Link.QueuedReplacement
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

def routes := [1,2,3,4,1,2,3,4]
def original : Endpoint :=
  ⟨Full.Koto.BranchCertificate.program,Full.Koto.BranchCertificate.initial,routes⟩

abbrev Votes := Fin 4
def one : Capacity := fun _ => 1

def inbox (a b : Votes) : Inbox
  | 1 => [.bool (decide (a.val ≥ 2))]
  | 2 => [.bool (a.val % 2 == 1)]
  | 3 => [.bool (decide (b.val ≥ 2))]
  | 4 => [.bool (b.val % 2 == 1)]
  | _ => []

def tableBit (a b : Votes) (t : Nat) : Bool :=
  inbox a b t == [.bool true]

namespace Producers

/-- Two bits select the left and right player programs, in that order. -/
abbrev Pairing := Fin 4
/-- Tables 1 through 4 choose their two player programs. -/
abbrev Roster := Nat → Pairing

def player (joins : Bool) (t : Nat) : Endpoint :=
  if joins then ⟨Ready.Koto.BranchCertificate.program,Ready.Koto.BranchCertificate.initial,[t,t]⟩
  else ⟨Away.Koto.BranchCertificate.program,Away.Koto.BranchCertificate.initial,[t,t]⟩

def tableAt (i : Nat) : Endpoint :=
  ⟨Table.Koto.BranchCertificate.program,Table.Koto.BranchCertificate.initial,[i,i+1,0,0,i,i+1]⟩

private def table (t : Nat) := tableAt (2*t+3)

private def owner (i : Nat) := if i ≤ 4 then i else (i-5)/2+1

private def joins (i : Nat) (p : Pairing) := if (i-5)%2 = 0 then p.val.testBit 0 else p.val.testBit 1

private def role (i : Nat) (p : Pairing) : Endpoint :=
  if i = 0 then original
  else if i ≤ 4 then table i
  else player (joins i p) (owner i)

/- Read the next send from the compiled program. Local replay below
also checks the negative case, so a missing send cannot count as false. -/
private def saysYes (c : Option Endpoint) (to : Nat) : Bool :=
  c.bind Endpoint.offer == some (.send to (.bool true))

private def ballot (t : Nat) (b : Bool) := saysYes (some (player b t)) t

private def inputs (t : Nat) (p : Pairing) : List Port :=
  [.recv (2*t+3) (.bool (ballot t (p.val.testBit 0))), .recv (2*t+4) (.bool (ballot t (p.val.testBit 1)))]

def vote (t : Nat) (p : Pairing) := saysYes (replayPorts (table t) (inputs t p)) 0

private def word (i : Nat) (p : Pairing) : List Port :=
  if i = 0 ∨ 13 ≤ i then []
  else if i ≤ 4 then inputs i p ++ [.send 0 (.bool (vote i p))]
  else [.send (owner i) (.bool (ballot (owner i) (joins i p)))]

private def pending (a b : Nat) (p : Pairing) : List Sequence.Value :=
  if b = 0 ∧ 1 ≤ a ∧ a ≤ 4 then [.bool (vote a p)] else []

def entry (x : Roster) : Room 13 :=
  ⟨fun i => role i (x (owner i)),Buffered.empty⟩

private def words (x : Roster) : Support.Words := fun i => word i (x (owner i))

private def residual (i : Nat) (p : Pairing) :=
  (replayPorts (role i p) (word i p)).getD (role i p)

def held (x : Roster) : Room 13 :=
  ⟨fun i => residual i (x (owner i)),
   fun (a,b) => pending a b (x (owner a))⟩

/-- A single schedule filled with placeholders. -/
def order : List Turn :=
  let v := Sequence.Value.bool false
  (List.range 8).map (fun i => Turn.send (i+5) (i/2+1) v) ++
    [1,2,3,4].flatMap fun t => [.recv (2*t+3) t v, .recv (2*t+4) t v, .send t 0 v]

private theorem plan (x : Roster) : Support.Schedule one (entry x) order (words x) := by
  have fits : (drain one Buffered.empty order).isSome = true := by decide
  refine ⟨by decide,⟨Buffered.empty,_,fun _ => rfl,(Option.some_get fits).symm⟩,fun i => ?_⟩
  by_cases small : i < 13
  · have h : ∀ (j : Fin 13) (p : Pairing),
        (word j p).map Support.erase = (localWord j order).map Support.erase := by decide
    exact h ⟨i,small⟩ _
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt small)
    rw [Nat.add_comm]
    simp only [words,word,show 13 ≤ k+13 by omega,or_true,ite_true]
    rfl

private theorem outside (i j : Nat) (p : Pairing) (hi : 13 ≤ i) :
    outgoing i (word j p) = [] ∧ incoming i (word j p) = [] := by
  unfold word
  split
  · exact ⟨rfl,rfl⟩
  · split
    · have h₁ : 2*j+3 ≠ i := by omega
      have h₂ : 2*j+4 ≠ i := by omega
      have h₀ : 0 ≠ i := by omega
      simp [inputs,incoming,outgoing,h₁,h₂,h₀]
    · have h : owner j ≠ i := by unfold owner; split <;> omega
      simp [incoming,outgoing,h]

private theorem checked (x : Roster) : Support.Compatible (entry x) (held x) (words x) := by
  constructor
  · have localOK : ∀ (i : Fin 13) (p : Pairing),
        (replayPorts (role i p) (word i p)).isSome = true := by decide
    intro i
    have h : (replayPorts ((entry x).roles i) (words x i)).isSome = true :=
      localOK i (x (owner i))
    change _ = some ((replayPorts ((entry x).roles i) (words x i)).getD ((entry x).roles i))
    generalize replayPorts _ _ = v at h ⊢
    cases v <;> simp_all
  · intro a b
    change [] ++ outgoing b (word a (x (owner a))) =
      incoming a (word b (x (owner b))) ++ pending a b (x (owner a))
    by_cases ha : a < 13
    · by_cases hb : b < 13
      · have h : ∀ (i j : Fin 13) (p q : Pairing), (owner i = owner j → p = q) →
            outgoing j (word i p) = incoming i (word j q) ++ pending i j p := by decide
        exact h ⟨a,ha⟩ ⟨b,hb⟩ _ _ (congrArg x)
      · rw [(outside b a _ (by omega)).1,show word b (x (owner b)) = [] by
          simp [word,show 13 ≤ b by omega]]
        simp [pending,show b ≠ 0 by omega,incoming]
    · rw [(outside a b _ (by omega)).2,show word a (x (owner a)) = [] by
        simp [word,show 13 ≤ a by omega]]
      simp [pending,show ¬a ≤ 4 by omega,outgoing]

def AtHold (z : List Turn) := ∀ i, (localWord i z).length = (localWord i order).length

/-- Project any joint restriction on player programs through the local
checks. The left side quantifies over all orders reaching this hold. -/
theorem possible_iff (allowed : Roster → Prop) (room : Room 13) :
    (∃ x z, allowed x ∧ Run one (entry x) z room ∧ AtHold z) ↔
      ∃ x, allowed x ∧ held x = room := by
  simpa [AtHold] using Support.support_iff allowed entry held words id
    (fun x _ => plan x) (fun x _ => checked x) room

theorem reaches (x : Roster) :
    Reachable one (entry x) (held x) ∧ Fits one (held x).queues ∧
    (held x).roles 0 = original := by
  have run := Support.reconstruct (plan x) (checked x)
  exact ⟨⟨_,run⟩,run_fits run (fun _ => Nat.zero_le _),rfl⟩

/-- All player and table choices have the same remaining program
after the four table votes. The queues still carry different data. -/
theorem same_roles (x y : Roster) : (held x).roles = (held y).roles := by
  have eq : ∀ (i : Fin 13) (p q : Pairing), residual i p = residual i q := by decide
  exact funext (fun i => eq i _ _)

/- The four messages already in flight determine the result. Once
they are read, there are only two distinct reply programs to check. -/
private def receive (a b c d : Bool) : List Turn :=
  [.recv 1 0 (.bool a), .recv 2 0 (.bool b), .recv 3 0 (.bool c), .recv 4 0 (.bool d)]

private def takeVotes (x : Roster) :=
  receive (vote 1 (x 1)) (vote 2 (x 2)) (vote 3 (x 3)) (vote 4 (x 4))

def unanimous (x : Roster) :=
  vote 1 (x 1) && vote 2 (x 2) && vote 3 (x 3) && vote 4 (x 4)

private def sending (b : Bool) : Room 13 :=
  let r := (replayPorts original (localWord 0 (receive b b b b))).getD original
  ⟨fun i => if i = 0 then r else residual i 0,Buffered.empty⟩

private theorem read_all (x : Roster) :
    Run one (held x) (takeVotes x) (sending (unanimous x)) := by
  apply (run_iff ..).mpr
  refine ⟨rfl,drain_iff.mpr ?_,fun i => ?_⟩
  · rintro ⟨i,j⟩
    by_cases toRef : j = 0
    · subst j
      rcases i with _|_|_|_|_|i
      all_goals first | rfl | simp [held,pending,owner,takeVotes,receive,operations,
        Turn.operation,Turn.request,QueueWord.replay,serve,sending,Buffered.empty]
    · simp [held,pending,takeVotes,receive,operations,Turn.operation,Turn.request,
        QueueWord.replay,sending,Buffered.empty,toRef,Ne.symm toRef]
  · by_cases h : i = 0
    · subst i
      have ref : ∀ a b c d, replayPorts original (localWord 0 (receive a b c d)) =
          some ((sending (a && b && c && d)).roles 0) := by decide
      exact ref _ _ _ _
    · have ne : i.val ≠ 0 := fun e => h (Fin.ext e)
      rw [same_roles x (fun _ => 0)]
      simp [takeVotes,receive,localWord,Turn.view,Turn.actor,ne,replayPorts,sending,h,held]

private def replies (b : Bool) : List Turn :=
  let v := Sequence.Value.bool b
  let finish := fun i => [Turn.localAction i, .localAction i]
  [1,2,3,4].map (fun i => Turn.send 0 i v) ++ finish 0 ++
    [1,2,3,4].flatMap (fun i =>
      [.recv 0 i v, .send i (2*i+3) v, .send i (2*i+4) v] ++ finish i) ++
    (List.range 8).flatMap fun j => .recv (j/2+1) (j+5) v :: finish (j+5)

def settled (b : Bool) : Room 13 :=
  ⟨fun _ => ⟨.pure (.bool b),⟨[],none⟩,[]⟩,Buffered.empty⟩

private theorem completed (x : Roster) :
    Run one (held x) (takeVotes x ++ replies (unanimous x)) (settled (unanimous x)) := by
  have done : ∀ b, accepts one (sending b) (replies b) = true ∧
      (∀ i, (after one (sending b) (replies b)).roles i = (settled b).roles i) ∧
      drained (after one (sending b) (replies b)).queues (replies b) = true := by decide
  obtain ⟨ok,last,clear⟩ := done (unanimous x)
  exact (read_all x).append (checked_complete ok last clear)

open Resize.Reports in
/-- Whenever the game stops after any authorized live changes, the
queues are empty and all thirteen roles have closed, released their
buffers and returned the vote determined by the compiled programs. -/
theorem live_result (x : Roster) {base w current u}
    (play : LiveRun one (entry x) base w current u) (stop : Stopped current u) :
    u = settled (unanimous x) := by
  have fits : Fits one (entry x).queues := fun _ => Nat.zero_le _
  have oldStop : Stopped one u := fun e v st => stop e v ((play.enabled fits).mpr st)
  have whole := (Support.reconstruct (plan x) (checked x)).append (completed x)
  exact (maximal_result (play.preserves fits).1 oldStop whole (stopped_of_returns (fun _ => rfl))).1

open Support.Resizing in
theorem related (x y : Roster) : Related one (held x) (held y) := by
  apply Related.of_order (completed x) (completed y) (fun _ => rfl) (fun _ => rfl)
  · rintro ⟨i,j⟩
    simp only [held,pending]
    split <;> rfl
  · have eq : ∀ a b, (replies a).map Support.blank = (replies b).map Support.blank := by decide
    rw [List.map_append,List.map_append,eq (unanimous x) (unanimous y)]
    rfl

open Resize.Reports in
/-- The original referee can use one resize policy across all
rosters. A change of referee still needs the actual decision test. -/
theorem resize_iff (x y : Roster) (next : Capacity) (base lower : Fin 13 → Nat) :
    Authorized one next (held x) base lower ↔ Authorized one next (held y) base lower :=
  (related x y).authorized_iff (reaches x).2.1 base lower

#koto_audit live_result
#koto_audit resize_iff

def pairVote (left right : Bool) : Votes :=
  if left then (if right then 3 else 2) else (if right then 1 else 0)

def west (x : Roster) := pairVote (vote 1 (x 1)) (vote 2 (x 2))
def east (x : Roster) := pairVote (vote 3 (x 3)) (vote 4 (x 4))

theorem heads (x : Roster) (j : Nat) : inbox (west x) (east x) j = (held x).queues (j,0) := by
  have decode : ∀ (a b c d : Bool) (i : Fin 5),
      inbox (pairVote a b) (pairVote c d) i =
        match i.val with
        | 0 => []
        | 1 => [.bool a]
        | 2 => [.bool b]
        | 3 => [.bool c]
        | _ => [.bool d] := by decide
  have h := decode (vote 1 (x 1)) (vote 2 (x 2)) (vote 3 (x 3)) (vote 4 (x 4))
  rcases j with _|_|_|_|_|j
  · exact h 0
  · exact h 1
  · exact h 2
  · exact h 3
  · exact h 4
  · change [] = pending (j+5) 0 (x (owner (j+5)))
    simp [pending,show ¬j+5 ≤ 4 by omega]

/-- A bit for each permitted pair of programs at table four. The
other three tables still have all four choices. -/
def choices (m : Fin 16) := (List.finRange 4).filter fun i => m.val.testBit i.val

def skipReports (m : Fin 16) :=
  !(choices m).isEmpty && (choices m).all fun p => !vote 4 p

structure Code where
  votes : Array (Array Bool)
  skipReports : Array Bool
  deriving Lean.ToJson

def code : Code :=
  ⟨((List.finRange 4).map fun i => ((List.finRange 4).map (vote (i.val+1))).toArray).toArray,
   ((List.finRange 16).map skipReports).toArray⟩

theorem reads :
    (∀ (i p : Fin 4), (code.votes[i.val]?.bind (·[p.val]?)) = some (vote (i.val+1) p)) ∧
    (∀ m : Fin 16, code.skipReports[m.val]? = some (skipReports m)) := by
  simp only [code, List.getElem?_toArray]
  decide

theorem eligibility :
    (∀ m : Fin 16, (choices m = [] ↔ m = 0)) ∧
    (∀ m : Fin 16, skipReports m = true ↔ 0 < m.val ∧ m.val < 8) ∧
    (∀ i : Fin 4, vote (i.val+1) 3 = true ∧ vote (i.val+1) 0 = false) := by decide

#koto_audit heads
#koto_audit reads
#koto_audit eligibility
#koto_audit possible_iff
#koto_audit reaches

end Producers

private def equalPlayers (a b : Votes) : Producers.Roster :=
  fun t => if tableBit a b t then 3 else 0

def start (a b : Votes) := Producers.entry (equalPlayers a b)
def heldRoom (a b : Votes) := Producers.held (equalPlayers a b)

/-- Equal partners give witnesses for all sixteen pairs. -/
theorem support (a b : Votes) :
    Reachable one (start a b) (heldRoom a b) ∧
    Fits one (heldRoom a b).queues ∧
    (heldRoom a b).roles 0 = original ∧
    ∀ j, (inbox a b j).IsPrefix ((heldRoom a b).queues (j,0)) := by
  obtain ⟨reach,fits,held⟩ := Producers.reaches (equalPlayers a b)
  refine ⟨reach,fits,held,fun j => ?_⟩
  by_cases h : j < 5
  · have votes : ∀ x y (i : Fin 5), inbox x y i <+: (heldRoom x y).queues (i,0) := by decide
    exact votes a b ⟨j,h⟩
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt h)
    rw [Nat.add_comm]
    exact List.nil_prefix

#koto_audit support

end Koto.Regions
