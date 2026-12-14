import Proof.Audit

/-! During a disputed round the referee repeats a schedule of camera and score
    requests. Each request admits a unit reply. This callback has no normal return. -/
namespace Koto.Examples.ReviewCycle
open OpenHandler.Discard OpenHandler.Discard.Recursive

private def phase (n tick : Nat) : Fin (n+1) := ⟨tick % (n+1), Nat.mod_lt _ (by omega)⟩
private def offset (n : Nat) (i : Fin (n+1)) := phase n (i.val+1)
private def label (m : BitVec (n+1)) (tick : Nat) := m.getLsbD (phase n tick).val

def graph (m : BitVec (n+1)) : Graph Bool (Fin (n+1)) where
  states := ⟨List.finRange _, List.mem_finRange⟩
  initial := 0
  next i a := if a = m.getLsbD i.val then some (offset n i) else none
  returns _ := false

private theorem next_phase (n tick : Nat) : offset n (phase n tick) = phase n (tick+1) := by
  apply Fin.ext; simp [offset,phase]

def word (m : BitVec (n+1)) (tick : Nat) : Nat → List Bool
  | 0 => []
  | len+1 => label m tick :: word m (tick+1) len

@[simp] private theorem length_word (m : BitVec (n+1)) (tick len : Nat) : (word m tick len).length = len := by
  induction len generalizing tick <;> simp_all [word]

theorem prefix_exact (m : BitVec (n+1)) (tick : Nat) (w : List Bool) :
    (w.foldl (graph m).step (some (phase n tick))).isSome = true ↔ w = word m tick w.length := by
  induction w generalizing tick with
  | nil => simp [word]
  | cons a w ih =>
    cases eq : decide (a = label m tick) with
    | true =>
      have hit := of_decide_eq_true eq
      have advance : (graph m).step (some (phase n tick)) a = some (phase n (tick+1)) := by
        change (if a = label m tick then some (offset n (phase n tick)) else none) = _
        simp [hit,next_phase]
      rw [List.foldl_cons,advance,ih]
      simp [word,hit]
    | false =>
      have miss := of_decide_eq_false eq
      have absent : (graph m).step (some (phase n tick)) a = none := by
        change (if a = label m tick then some (offset n (phase n tick)) else none) = none
        simp [miss]
      simp [absent,Graph.dead,word,miss]

theorem never_returns (m : BitVec (n+1)) (w : List Bool) : ¬(graph m).source.cut w .returned := by
  change ¬((graph m).reached w).any (fun _ => false) = true
  cases (graph m).reached w <;> simp

private theorem bit_at (m : BitVec (n+1)) (tick len i : Nat) (hi : i < len) :
    (word m tick len)[i]'(by simpa using hi) = label m (tick+i) := by
  induction len generalizing tick i with
  | zero => omega
  | succ len ih =>
    cases i with
    | zero => simp [word]
    | succ i =>
      simpa [word,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ih (tick+1) i (by omega)

private abbrev Answers := fun _ : Bool => Unit
private def answer (_ : Bool) := ()

private theorem snoc_word (m : BitVec (n+1)) (t k : Nat) :
    word m t (k+1) = word m t k ++ [label m (t+k)] := by
  induction k generalizing t with
  | zero => simp [word]
  | succ k ih =>
    change label m t :: word m (t+1) (k+1) = label m t :: (word m (t+1) k ++ [label m (t+(k+1))])
    rw [ih (t+1), show t+1+k = t+(k+1) by omega]

theorem prefix_bits (a b : BitVec (n+1)) (k : Nat) :
    word a 0 k = word b 0 k ↔ a.setWidth (min k (n+1)) = b.setWidth (min k (n+1)) := by
  rw [BitVec.eq_of_getLsbD_eq_iff]
  constructor
  · intro eq i hi
    have inside : i < k := Nat.lt_of_lt_of_le hi (Nat.min_le_left ..)
    have slot : i < n+1 := Nat.lt_of_lt_of_le hi (Nat.min_le_right ..)
    have same := congrArg (fun x : List Bool => x[i]?) eq
    rw [List.getElem?_eq_getElem (by simpa using inside), List.getElem?_eq_getElem (by simpa using inside),
      bit_at a 0 k i inside,bit_at b 0 k i inside] at same
    simpa [hi,label,phase,Nat.mod_eq_of_lt slot] using same
  · intro h
    apply List.ext_getElem (by simp)
    intro i ia _
    have inside : i < k := by simpa using ia
    have slot : i % (n+1) < min k (n+1) := Nat.lt_min.mpr
      ⟨Nat.lt_of_le_of_lt (Nat.mod_le ..) inside,Nat.mod_lt _ (by omega)⟩
    simpa [bit_at a 0 k i inside,bit_at b 0 k i inside,label,phase,slot] using h (i % (n+1)) slot

private def prefixHandler (m : BitVec (n+1)) (k : Nat) : TestStack Answers Unit Unit :=
  watch (some (label m k)) (encodeReplies answer (word m 0 k))

/-- To test a prefix of positive length, inspect only the slots reached by that
    prefix. Later periods add no new bits to the guard. -/
theorem prefix_guard (old want : BitVec (n+1)) (k : Nat) :
    Allows (graph old).source (prefixHandler want k) ↔
      old.setWidth (min (k+1) (n+1)) ≠ want.setWidth (min (k+1) (n+1)) := by
  rw [prefixHandler, prefix_test answer _ trivial (graph old).coherent]
  have wordEq : word want 0 k ++ [label want k] = word want 0 (k+1) := by simpa using (snoc_word want 0 k).symm
  rw [wordEq]
  apply not_congr
  apply Iff.trans _ (prefix_bits old want (k+1))
  exact (prefix_exact old 0 _).trans (by simp [eq_comm])

theorem three_slot_mask (old want : BitVec 3) (k : Nat) :
    Allows (graph old).source (prefixHandler want k) ↔
      ((old.toNat ^^^ want.toNat) &&& (2^(min (k+1) 3) - 1)) ≠ 0 := by
  have mask : ∀ a b : BitVec 3, ∀ width : Fin 4, a.setWidth width ≠ b.setWidth width ↔
      ((a.toNat ^^^ b.toNat) &&& (2^width.val - 1)) ≠ 0 := by decide +kernel
  exact (prefix_guard old want k).trans (mask old want ⟨min (k+1) 3, by omega⟩)

/-- A receiver supporting every future ordinary-discard test can recover
    every slot of the announced positive period, even though neither source returns. -/
theorem schedule_exact (a b : BitVec (n+1)) :
    Indistinguishable (graph a).source (graph b).source Answers ↔ a = b := by
  constructor
  · intro all
    have obs := ((clients_iff answer _ _ (graph a).coherent (graph b).coherent).mp all).2 trivial
    let w := word a 0 (n+1)
    have pa : (graph a).source.cut w .pending :=
      (prefix_exact a 0 w).mpr (by simp [w])
    have pb := (obs w .pending).mp pa
    have eq : word a 0 (n+1) = word b 0 (n+1) := by simpa [w] using (prefix_exact b 0 w).mp pb
    have fullWidth (w : Nat) (hw : w = n+1) (h : a.setWidth w = b.setWidth w) : a = b := by
      subst w
      simpa only [BitVec.setWidth_eq] using h
    exact fullWidth _ (Nat.min_self _) ((prefix_bits a b (n+1)).mp eq)
  · rintro rfl; exact fun _ => Iff.rfl

theorem message_bound (send : BitVec (n+1) → Fin k)
    (exactReport : ∀ a b, send a = send b → Indistinguishable (graph a).source (graph b).source Answers) :
    2^(n+1) ≤ k := by
  let f := fun i : Fin (2^(n+1)) => send (BitVec.ofFin i)
  have one : Function.Injective f := fun _ _ h =>
    congrArg BitVec.toFin ((schedule_exact _ _).mp (exactReport _ _ h))
  have unique : ((List.finRange (2^(n+1))).map f).Nodup := (List.nodup_finRange _).map (f := f) (fun _ _ ne same => ne (one same))
  have sub : (List.finRange (2^(n+1))).map f ⊆ List.finRange k := fun i _ => List.mem_finRange i
  simpa using unique.length_le_of_subset sub

private def requests : Enumeration Bool := ⟨[false,true], by intro b; cases b <;> simp⟩

namespace Reviews
open RecursiveFunctions.Usage RecursiveFunctions.Usage.Roles

-- The fourth role runs only if the recursive call returns. Each lap
-- adds a frame waiting for that result.
private def body : Source :=
  .app (.recFun atom atom (.app (.var 6)
    (.app (.var 1) (.app (.var 5) (.app (.var 4) (.app (.var 3) (.var 0))))))) (.var 0)

private def schedule : Cycle (Fin 4) :=
  (Cycle.search 4 body.raw 4).get (by decide +kernel)

theorem certified : Cycle.Certified body schedule :=
  Cycle.checked (by decide +kernel) (Option.some_get _).symm

private def slots (m : BitVec 3) := schedule.map fun i => m.getLsbD i.val

def derived (m : BitVec 3) := (slots m).graph

private theorem periods (m : BitVec 3) (i : Nat) :
    (slots m).word i = word m 0 (3*i) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Cycle.word,ih,Nat.mul_succ,snoc_word,snoc_word,snoc_word]
    have lap : (slots m).period = [m.getLsbD 0,m.getLsbD 1,m.getLsbD 2] := rfl
    simp [lap,label,phase,Nat.add_mod]

/-- The source program and the rotating three-bit host have exactly the
    same request cuts, including all unfinished votes. -/
theorem source_exact (m : BitVec 3) (w : List Bool) (b : Boundary) :
    (Cycle.requests body.raw (fun i : Fin 4 => m.getLsbD i.val)).cut w b ↔
      (graph m).source.cut w b := by
  rw [← certified.recurrence.source,Cycle.graph_exact]
  cases b with
  | returned => exact iff_of_false (by simp) (never_returns _ _)
  | pending =>
    change (_ = _ ∧ (slots m).covers w) ↔
      (w.foldl (graph m).step (some (phase 2 0))).isSome = true
    rw [prefix_exact]
    constructor
    · rintro ⟨_,i,p⟩
      rw [periods] at p
      apply List.ext_getElem (by simp)
      intro j hj _
      have bound : j < 3*i := by simpa using Nat.lt_of_lt_of_le hj p.length_le
      rw [p.getElem hj,bit_at _ _ _ _ bound,bit_at _ _ _ _ hj]
    · intro eq
      refine ⟨rfl,w.length,?_⟩
      rw [periods]
      have longer (k : Nat) (le : w.length ≤ k) : w <+: word m 0 k := by
        obtain ⟨extra,rfl⟩ := Nat.exists_eq_add_of_le le
        clear le
        induction extra with
        | zero => rw [Nat.add_zero,← eq]; exact List.prefix_rfl
        | succ _ ih => rw [Nat.add_succ,snoc_word]; exact ih.trans (List.prefix_append ..)
      exact longer _ (by omega)

private theorem suffix (m : BitVec 3) (t k : Nat) :
    word m 0 (t+k) = word m 0 t ++ word (m.rotateRight t) 0 k := by
  have split (i : Nat) : word m i (t+k) = word m i t ++ word m (i+t) k := by
    induction t generalizing i with
    | zero => simp [word]
    | succ t ih =>
      rw [Nat.succ_add,word,ih,word,List.cons_append,show i+1+t = i+t.succ by omega]
  rw [split,Nat.zero_add]
  congr 1
  apply List.ext_getElem (by simp)
  intro i hi _
  have inside : i < k := by simpa using hi
  rw [bit_at _ _ _ i inside,bit_at _ _ _ i inside]
  simp only [label,phase,Nat.zero_add,BitVec.getLsbD_rotateRight]
  split
  · congr 1; omega
  · rw [decide_eq_true (by omega),Bool.true_and]
    congr 1; omega

private def live (m : BitVec 3) (p : Residual 4 body.raw) :=
  Cycle.requests p.remaining (fun i : Fin 4 => m.getLsbD i.val)

/-- Rotate once per answer. Local computation and waiting stack frames
    contribute no bits to the future request schedule. -/
theorem current (m : BitVec 3) (p : Residual 4 body.raw) :
    live m p = (graph (m.rotateRight p.word.length)).source := by
  suffices (live m p).cut = (graph (m.rotateRight p.word.length)).source.cut from
    congrArg (OpenHandler.Discard.Recursive.Source.mk True) this
  let u := p.word.map fun i => m.getLsbD i.val
  have seen : (graph m).source.cut u .pending :=
    (source_exact m _ _).mp ⟨_,_,_,p.path,rfl,by simp⟩
  have past := (prefix_exact m 0 u).mp seen
  funext w b
  apply propext
  rw [live,Cycle.after_path p.path,source_exact]
  cases b with
  | returned => exact iff_of_false (never_returns _ _) (never_returns _ _)
  | pending =>
    refine (prefix_exact m 0 (u ++ w)).trans (Iff.trans ?_ (prefix_exact _ 0 w).symm)
    rw [List.length_append,suffix,← past,List.append_cancel_left_eq]
    simp [u]

/-- The two workers need not start with the same schedule or have
    answered the same number of requests. -/
theorem handoff_iff (a b : BitVec 3) (p q : Residual 4 body.raw) :
    Indistinguishable (live a p) (live b q) Answers ↔
      a.rotateRight p.word.length = b.rotateRight q.word.length := by
  rw [current,current,schedule_exact]

/-- Even at a fixed live cut, supporting every later test needs eight
    distinct reports when the sender alone knows the schedule. -/
theorem live_bound (p : Residual 4 body.raw) (send : BitVec 3 → Fin k)
    (ok : ∀ a b, send a = send b → Indistinguishable (live a p) (live b p) Answers) :
    8 ≤ k := by
  have inj : ∀ r : Fin 3, ∀ a b : BitVec 3, a.rotateRight r.val = b.rotateRight r.val → a = b :=
    by decide +kernel
  apply message_bound (n := 2) send
  intro a b eq
  apply (schedule_exact a b).mpr
  apply inj ⟨p.word.length % 3, by omega⟩
  simpa using (handoff_iff a b p p).mp (ok a b eq)

theorem host_step (m : BitVec 3) :
    (m.rotateRight 1).toNat = m.toNat >>> 1 ||| ((m.toNat &&& 1) <<< 2) := by
  revert m
  decide +kernel

private def atStep (m : BitVec 3) (fuel : Nat) :=
  Cycle.future certified.recurrence (fun i => m.getLsbD i.val) (observe 4 fuel body.raw)

#eval show IO Unit from do
  let path := "examples/lobby/referee/reviews.kir"
  let bytes ← IO.FS.readBinFile path
  checkSource path bytes ["first","second","third","award"] body
  -- At entry the first requests differ. After two camera answers the
  -- old callback has the same future as a fresh score-first callback.
  let fresh := atStep 1 0
  unless Graph.compare requests (atStep 4 0) fresh == some ⟨[false],.pending⟩ &&
      (Graph.compare requests (atStep 4 3) fresh).isNone &&
      (Graph.compare requests (atStep 4 7) fresh).isNone do
    throw (IO.userError "incorrect review handoff after rotation")

#koto_audit certified
#koto_audit source_exact
#koto_audit current
#koto_audit handoff_iff
#koto_audit live_bound
#koto_audit host_step
end Reviews

private def silent (returns : Bool) : Graph Bool Unit where
  states := ⟨[()], by intro x; cases x; simp⟩
  initial := ()
  next _ _ := none
  returns _ := returns

/-- Both graphs have no returning path. The second can already issue a camera request. -/
theorem silent_or_review :
    ¬Indistinguishable (silent false).source (graph (0#3)).source Answers := by
  intro same
  have obs := ((clients_iff answer _ _ (silent false).coherent (graph (0#3)).coherent).mp same).2 trivial
  have hit := (obs [false] .pending).mpr (by rfl)
  cases hit

/-- The empty pending cut is shared. A real return at that same point can be tested. -/
theorem silent_or_return :
    ¬Indistinguishable (silent false).source (silent true).source Answers := by
  intro same
  have obs := ((clients_iff answer _ _ (silent false).coherent (silent true).coherent).mp same).2 trivial
  cases (obs [] .returned).mpr rfl

private theorem zero_word (n m tick k : Nat) :
    word (0 : BitVec (n+1)) tick k = word (0 : BitVec (m+1)) tick k := by
  induction k generalizing tick <;> simp_all [word,label]

/-- One state and three states present the same infinite stream. -/
theorem different_presentations :
    Graph.compare requests (graph (0#1)) (graph (0#3)) = none := by
  apply (Graph.compare_none ..).mpr
  intro w e
  cases e with
  | pending =>
    have eq : word (0#1) 0 w.length = word (0#3) 0 w.length := zero_word 0 2 0 _
    exact (prefix_exact (0#1) 0 w).trans
      ((iff_of_eq (congrArg (w = ·) eq)).trans (prefix_exact (0#3) 0 w).symm)
  | returned => exact iff_of_false (never_returns _ _) (never_returns _ _)

#eval show IO Unit from do
  unless Graph.compare requests (silent false) (graph (0#3)) == some ⟨[false],.pending⟩ &&
      Graph.compare requests (silent false) (silent true) == some ⟨[],.returned⟩ &&
      (Graph.compare requests (graph (0#1)) (graph (0#3))).isNone do
    throw (IO.userError "unexpected recurring review comparison")

private def marked (m : BitVec 3) : Graph (Option Bool) (Reviews.slots m).Cursor :=
  { Reviews.derived m with next := fun q event => event.bind ((Reviews.derived m).next q) }

private def markedLabels : Enumeration (Option Bool) := requests.option

private def requestString (w : List Bool) : String := String.ofList (w.map fun b => if b then 's' else 'c')

/-- Reconstruct the observer and run it on an unfolding long enough to reach
    its decision. The query in the third round reads two extra periods. -/
private def row (ticket : Nat) : String :=
  let old := BitVec.ofNat 3 (ticket / 8 % 8)
  let new := BitVec.ofNat 3 (ticket % 8)
  let same := (Graph.compare requests (Reviews.derived old) (Reviews.derived new)).isNone
  let round := ticket / 64
  let length := ((List.range 3).find? (fun i => old.getLsbD i != new.getLsbD i)).map (·+1) |>.getD 3
  let depth := if round = 1 then new.toNat % 3 + 1 else length + (if round = 2 then 6 else 0)
  let want := if round = 2 then old else new
  let returnOnly := round = 0 && same
  let program := if returnOnly then returnsExactly answer [] else prefixHandler want (depth-1)
  let tree := (marked old).unfold markedLabels depth (marked old).initial
  let allows := (Tree.plug program tree).check fun _ _ => true
  let dropped := round = 1 && allows
  let observed := if dropped then "-" else requestString (word old 0 (if returnOnly then 1 else depth))
  String.intercalate " " [toString old.toNat,toString new.toNat,toString same,toString dropped,
    toString (!dropped && !allows),observed]

def replay (input : String) : Except String Unit := do
  let rows := input.splitOn "\n"
  unless rows.length = 193 && rows.getLast? == some "" do
    throw "expected 192 completed review handoffs"
  for i in [:192] do
    let expected := row i
    unless rows[i]? == some expected do
      throw s!"handoff {i} differs from the installed observer; expected {expected}"

namespace Withdrawal
open OpenHandler

private inductive RoundRequest | vote | withdraw deriving DecidableEq, Repr
private abbrev RoundReply : RoundRequest → Type | .vote => Unit | .withdraw => Empty
private def roundReply : (a : RoundRequest) → Option (RoundReply a) | .vote => some () | .withdraw => none
private def requests : Enumeration RoundRequest := ⟨[.vote,.withdraw],by intro a; cases a <;> simp⟩

/-- A referee can withdraw only after receiving a vote. A disputed round may keep waiting. -/
private def disputedRound (mayWithdraw : Bool) : Graph RoundRequest Bool where
  states := ⟨[false,true],by intro b; cases b <;> simp⟩
  initial := false
  next
    | _, .vote => some true
    | seen, .withdraw => if mayWithdraw && seen then some false else none
  returns _ := false

private def roundFinding := Graph.literalDifference requests (disputedRound false) (disputedRound true) roundReply
#guard Graph.pendingGap requests (disputedRound true) (disputedRound true) == none
#guard roundFinding == some ⟨[.vote,.withdraw],.pending⟩

/-- Replay the reported cut on the saved handler. It can answer a vote and stop at withdrawal. -/
private def roundReplay : Bool := Id.run do
  let some d := roundFinding | return false
  let some s := observeCut? roundReply d.word d.boundary | return false
  let pass := fun (w : List RoundRequest) =>
    let tree : Tree (Option RoundRequest) := w.foldr (fun a t => .ask (some a) t) .hole
    (tree.plug s).check (fun _ _ => true)
  return pass [] && pass [.vote] && pass [.vote,.vote] && !pass [.vote,.withdraw]

#guard roundReplay
#guard (observeCut? roundReply [.vote,.withdraw] .returned).isNone
#guard (observeCut? roundReply [.withdraw,.vote] .pending).isNone

/-- After a withdrawal, a saved ballot asks for review and waits. An edited
    ballot may add one final request while the producer still waits. -/
private def ballot (last : Option RoundRequest) : Graph RoundRequest (Fin 4) where
  states := ⟨List.finRange 4,List.mem_finRange⟩
  initial := 0
  next i a := match i.val,a with
    | 0,.withdraw => some 1
    | 1,.vote => some 2
    | 2,_ => if last == some a then some 3 else none
    | _,_ => none
  returns _ := false

private def voteReview : ResumedClose.Probe RoundRequest := ⟨.vote,some .withdraw⟩
private def changedBallot := ResumedClose.difference requests (ballot none) (ballot (some .withdraw)) roundReply

#guard Graph.literalDifference requests (ballot none) (ballot (some .withdraw)) roundReply == none
#guard changedBallot == some (voteReview,⟨[.withdraw,.vote,.withdraw],.pending⟩)

private def ballotAccepts (w : List RoundRequest) (endAt : Tree (Option RoundRequest)) : Bool :=
  let saved := w.foldr (fun a t => .ask (some a) t) endAt
  (saved.plug (ResumedClose.stack (R := RoundReply) voteReview ())).check (fun _ _ => true)

#guard ballotAccepts [.withdraw,.vote] .hole
#guard !ballotAccepts [.withdraw,.vote,.withdraw] .hole
#guard !ballotAccepts [.vote] .ret

/-- Forward withdrawals, answer the first vote and inspect the next request. -/
private def repeatedVote := ShallowGraph.difference roundReply requests (ballot none) (ballot (some .vote))

#guard repeatedVote == some ([.withdraw,.vote],some .vote)
#guard ShallowGraph.difference roundReply requests (ballot none) (ballot (some .withdraw)) == none

private def replayVotes : Bool := Id.run do
  let some (script,target) := repeatedVote | return false
  let stack := (ShallowGraph.receiver roundReply script target).stack (X := Unit)
  let pass := fun (w : List RoundRequest) (tail : Tree (Option RoundRequest)) =>
    ((w.foldr (fun a t => .ask (some a) t) tail).plug stack).check (fun _ _ => true)
  return pass [.withdraw,.vote] .hole && !pass [.withdraw,.vote,.vote] .hole &&
    pass [.withdraw,.vote,.withdraw] .hole && !pass [.withdraw,.vote,.vote] .ret

#guard replayVotes

/-- Both ballots allow withdrawal after one vote. The edit also permits it
    after two votes on the branch that used to wait. Neither ballot returns. -/
private def branchedBallot (late : Bool) : Graph RoundRequest (Fin 5) where
  states := ⟨List.finRange _,List.mem_finRange⟩
  initial := 0
  next i a := match i.val,a with
    | 0,.withdraw => some 1
    | 1,.vote => some 2
    | 2,.vote => some 3
    | 2,.withdraw => some 4
    | 3,.withdraw => if late then some 4 else none
    | _,_ => none
  returns _ := false

#guard ReviewDepth.capacity requests (branchedBallot false) voteReview == .finite 1
#guard ReviewDepth.capacity requests (branchedBallot true) voteReview == .finite 2
#guard ReviewDepth.capacity requests (disputedRound false) voteReview == .finite 0
#guard ReviewDepth.capacity requests (disputedRound true) voteReview == .unbounded

private def selectedVote := ReviewDepth.difference requests (branchedBallot false) (branchedBallot true) roundReply

#guard selectedVote == some ⟨voteReview,1,⟨[.withdraw,.vote,.vote,.withdraw],.pending⟩⟩

private def replaySelectedVote : Bool := Id.run do
  let some change := selectedVote | return false
  let some reply := roundReply change.probe.review | return false
  let receiver := ReviewDepth.stack change.probe reply change.skip
  let accepts := fun (w : List RoundRequest) =>
    let tree : Tree (Option RoundRequest) := w.foldr (fun a t => .ask (some a) t) .hole
    (tree.plug receiver).check (fun _ _ => true)
  return accepts [.withdraw,.vote,.withdraw] && accepts [.withdraw,.vote,.vote] && !accepts change.cut.word

#guard replaySelectedVote

/-- One author supplies a callback that allows withdrawal. Another author
    supplies the next voting stage. Can an edit now return into that stage? -/
private def reviewStage (repeatVotes mayReturn : Bool) : Graph RoundRequest Unit where
  states := ⟨[()],by simp⟩
  initial := ()
  next _ a := if a == .withdraw || repeatVotes then some () else none
  returns _ := mayReturn

private def stageReport (repeatVotes mayReturn : Bool) :=
  ReviewContext.report requests (reviewStage repeatVotes mayReturn) voteReview

-- Neither stage issues a vote of its own. The new normal return makes
-- the next stage's vote reachable after the caller's opening vote.
#guard ReviewDepth.capacity requests (reviewStage false false) voteReview == .finite 0
#guard ReviewDepth.capacity requests (reviewStage false true) voteReview == .finite 0
#guard stageReport false false == .bounded 1 (some 0)
#guard stageReport false true == .bounded 1 (some 1)
#guard (stageReport false false).separate (stageReport false true) == some ⟨some 1,1⟩

private theorem no_stage_vote (w : List RoundRequest) (q : Option Unit)
    (live : (w.foldl (reviewStage false false).step q).isSome = true) :
    ReviewDepth.exposed voteReview 1 w .pending = false := by
  induction w generalizing q with
  | nil => rfl
  | cons a w ih =>
    cases a with
    | withdraw => exact ih _ live
    | vote =>
      have dead : (reviewStage false false).step q .vote = none := by cases q <;> rfl
      rw [List.foldl_cons,dead,Graph.dead] at live
      contradiction

private theorem next_vote_distinguishes :
    let e : ReviewContext.Experiment := ⟨some 1,1⟩
    let receiver := ReviewDepth.stack (R := RoundReply) voteReview () e.skip
    Allows ((e.context .vote).plug (reviewStage false false).source) receiver ∧
      ¬Allows ((e.context .vote).plug (reviewStage false true).source) receiver := by
  let e : ReviewContext.Experiment := ⟨some 1,1⟩
  change Allows ((e.context voteReview.review).plug (reviewStage false false).source)
      (ReviewDepth.stack (R := RoundReply) voteReview () e.skip) ∧
    ¬Allows ((e.context voteReview.review).plug (reviewStage false true).source)
      (ReviewDepth.stack (R := RoundReply) voteReview () e.skip)
  rw [ReviewContext.experiment_exact (R := RoundReply) voteReview (reviewStage false false).source e (),
    ReviewContext.experiment_exact (R := RoundReply) voteReview (reviewStage false true).source e ()]
  rw [show e.skip = 0+1 by rfl, show e.suffix = some 1 by rfl,
    ReviewContext.transfer_return,ReviewContext.transfer_return]
  have never (w : List RoundRequest) : ¬(reviewStage false false).source.cut w .returned := by
    change ¬((reviewStage false false).reached w).any (fun _ => false) = true
    cases (reviewStage false false).reached w <;> simp
  constructor
  · refine ⟨trivial,?_⟩
    rintro (⟨w,b,cut,hit⟩ | ⟨w,cut,_⟩)
    · cases b with
      | pending => exact Bool.noConfusion ((no_stage_vote w (some ()) cut).symm.trans hit)
      | returned => exact never w cut
    · exact never w cut
  · exact fun ok => ok.2 (.inr ⟨[],rfl,Nat.zero_le _⟩)

-- With arbitrarily many votes before withdrawal, either return policy
-- gives every surrounding caller the same discard decision for this receiver.
#guard stageReport true false == .unboundedStops
#guard stageReport true true == .unboundedStops

private theorem recurring_withdrawal (ret : Bool) (n : Nat) :
    ReviewContext.Stops voteReview (reviewStage true ret).source n := by
  refine ⟨List.replicate n .vote ++ [.withdraw],.pending,?_,?_⟩
  · have live (w : List RoundRequest) : w.foldl (reviewStage true ret).step (some ()) = some () := by
      induction w with | nil => rfl | cons a w ih => cases a <;> exact ih
    exact congrArg Option.isSome (live _)
  · induction n with
    | zero => rfl
    | succ n ih => exact ih

private theorem recurring_stage_equivalent :
    ReviewContext.Preserves (R := RoundReply) voteReview () (reviewStage true false).source (reviewStage true true).source ∧
    ReviewContext.Preserves (R := RoundReply) voteReview () (reviewStage true true).source (reviewStage true false).source := by
  have keep (a b : Bool) : ReviewContext.Preserves (R := RoundReply) voteReview ()
      (reviewStage true a).source (reviewStage true b).source := by
    apply ReviewContext.preserves_of_includes (R := RoundReply) (s := (reviewStage true a).source)
      (t := (reviewStage true b).source) voteReview (fun _ => trivial) _ ()
    exact ReviewContext.includes_of_bounds _ (fun n _ => recurring_withdrawal a n) (.inl (recurring_withdrawal a))
  exact ⟨keep false true,keep true false⟩

#koto_audit next_vote_distinguishes
#koto_audit recurring_stage_equivalent

end Withdrawal

#koto_audit prefix_bits
#koto_audit prefix_guard
#koto_audit three_slot_mask
#koto_audit prefix_exact
#koto_audit never_returns
#koto_audit schedule_exact
#koto_audit message_bound
#koto_audit silent_or_review
#koto_audit silent_or_return
#koto_audit different_presentations
end Koto.Examples.ReviewCycle

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected the recurring-review observation file")
  if let .error msg := Koto.Examples.ReviewCycle.replay (← IO.FS.readFile path) then
    throw (IO.userError msg)
  IO.println "Replayed 192 recurring review handoffs."
