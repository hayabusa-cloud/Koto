import SixTables
import Switch

/-! Change a referee's next peers after zero, one or two scheduled
votes. The host owns its route. Only the designated marker and old
observer state cross the observation boundary. -/
namespace Koto.Regions.SixTables
open Link Link.Buffered Producers Participation Participation.Order Participation.Switch
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

inductive Cut where
  | start | afterFive | afterOne
  deriving DecidableEq

def past : Cut → List (Slot Nat)
  | .start => []
  | .afterFive => [(5,.optional)]
  | .afterOne => [(5,.optional),required 1]

def future : Cut → List (Slot Nat)
  | .start => shifted
  | .afterFive => [required 1,required 2,required 3,(6,.optional),required 4]
  | .afterOne => [required 2,required 3,(6,.optional),required 4]

def small := (machine early.length).on (disclose (distance early))
def wide := fourth.on four
def tall := (modular 2 5).on three

private def cuts := [Cut.start,.afterFive,.afterOne]
private def point (k : Cut) := (past k,future k)
private def states : List (Bool ⊕ Bool) := [.inl false,.inl true,.inr false,.inr true]
private def entries : List (Fin 3 ⊕ Bool) := [.inl 0,.inl 1,.inl 2,.inr false,.inr true]

/-- Try each cut together with the first. The resulting two classes
must still be checked in full. -/
def markCut (k : Cut) := !states.all fun q =>
  (Compile.choose small tall [point .start,point k] entries q).isSome

theorem signal (k : Cut) : markCut k = (k == .afterOne) := by cases k <;> decide

private def group (passed : Bool) :=
  (cuts.filter fun k => markCut k == passed).map point

def resume (passed : Bool) (q : Bool ⊕ Bool) :=
  (Compile.choose small tall (group passed) entries q).getD (.inr false)

/-- The search succeeds at every entry, including the terminal
verdicts. No fallback or history is needed at run time. -/
theorem populated (p : Bool) (q : Bool ⊕ Bool) :
    Compile.choose small tall (group p) entries q = some (resume p q) := by
  cases p <;> rcases q with (_|_)|(_|_) <;> decide

theorem compiled_row (p : Bool) : Compile.Sound small tall (group p) (resume p) :=
  (Compile.cells ..).mp fun q => List.find?_some (populated p q)

/-- Three independent designs. Either change the alphabet without
a signal, retain a third state throughout, or mark the switch. -/
theorem transfers (k : Cut) :
    Transfer small wide id (past k) (future k) ∧
    Transfer tall tall id (past k) (future k) ∧
    Transfer small tall (resume (markCut k)) (past k) (future k) := by
  have a : Compile.Sound small wide (cuts.map point) id := by
    apply (Compile.cells ..).mp
    rintro ((_ | _) | (_ | _)) <;> decide
  have b : Compile.Sound tall tall (cuts.map point) id := by
    apply (Compile.cells ..).mp
    rintro (i | (_ | _))
    · revert i
      decide
    all_goals decide
  have mem : k ∈ cuts := by cases k <;> decide
  have all := List.mem_map_of_mem (f := point) mem
  have cell : point k ∈ group (markCut k) :=
    List.mem_map_of_mem (List.mem_filter.mpr ⟨mem,by simp⟩)
  exact ⟨fun u v => a.2 _ all u v,fun u v => b.2 _ all u v,
    fun u v => (compiled_row _).2 _ cell u v⟩

#koto_audit signal
#koto_audit populated
#koto_audit compiled_row

variable {S T : Type}

def Works (old : Observer S (Event Nat)) (new : Observer T (Event Nat))
    (move : Cut → S ⊕ Bool → T ⊕ Bool) :=
  ∀ (k : Cut) (x : Roster),
    let g := Guests.of x
    new.run (move k (old.decideOn (events (past k) g x))) (events (future k) g x) = .inr (win x)

theorem split_events (k : Cut) (g : Guests) (x : Roster) :
    events shifted g x = events (past k) g x ++ events (future k) g x := by
  have eq : shifted = past k ++ future k := by cases k <;> rfl
  rw [eq]
  simp [events]

theorem works {old : Observer S (Event Nat)} {new : Observer T (Event Nat)}
    {move : Cut → S ⊕ Bool → T ⊕ Bool}
    (h : ∀ k, Transfer old new (move k) (past k) (future k)) : Works old new move := by
  intro k x g
  have eq : shifted = past k ++ future k := by cases k <;> rfl
  obtain ⟨b,d,a,c,ans⟩ := split_play eq g x
  rw [← result x,← ans]
  exact h k a c

#koto_audit transfers
#koto_audit works

/-- Even if correctness is tested only on realizable player lineups,
the signal must distinguish the start from the cut after table one. -/
theorem minimum {C : Type} (marker : Cut → C) (move : C → Bool ⊕ Bool → Fin 3 ⊕ Bool)
    (old : Machine) (f : Event Nat → Fin 3) (new : Observer (Fin 3) (Fin 3))
    (code : Event Nat → Fin 3)
    (before : ∀ x, (old.on f).decideOn (events early (Guests.of x) x) = .inr (win x))
    (change : Works (old.on f) (new.on code) (fun k => move (marker k))) :
    marker .start ≠ marker .afterOne := by
  have ok : Exact (old.on f) early := by
    intro w d h
    obtain ⟨x,rfl,rfl⟩ := covers scheduled.1 h
    exact before x
  intro same
  apply hidden (s := 5) (t := required 1) (a := 6) (u := required 2)
    (v := required 3) (r := required 4) ok new code (move (marker .start))
  · intro p b w d a h
    cases a
    obtain ⟨x,ev,ans⟩ := covers shift_legal h
    rw [← ev,← ans]
    exact change .start x
  · intro p b w d a h
    obtain ⟨x,ev,ans⟩ := covers shift_legal (join a h)
    rw [split_events .afterOne] at ev
    have pair : events (past .afterOne) (Guests.of x) x = p ∧
        events (future .afterOne) (Guests.of x) x = w := by
      generalize Guests.of x = g at ev ⊢
      cases a <;> rename_i a <;> cases a <;> rename_i a <;> cases a <;> cases g <;>
        simp [events,past,tables,hosts,required,sample] at ev ⊢ <;> simp_all
    rw [same,← pair.1,← pair.2,← ans]
    exact change .afterOne x

#koto_audit minimum

/-- With the modular target the same collision occurs if table five
has already been skipped. This characterizes every sufficient signal
for this pair of machines, including signals with more than two values. -/
theorem signal_iff {C : Type} [DecidableEq C] (marker : Cut → C) :
    (∃ move : C → Bool ⊕ Bool → Fin 3 ⊕ Bool, Works small tall (fun k => move (marker k))) ↔
      marker .start ≠ marker .afterOne ∧ marker .afterFive ≠ marker .afterOne := by
  constructor
  · rintro ⟨move,h⟩
    have good := h .afterOne (fun _ => 3)
    have bad := h .afterFive (fun i => if i ≤ 4 then 3 else 0)
    have initial := h .start (fun i => if i ≤ 4 then 3 else 0)
    have mapped (q : Fin 3 ⊕ Bool) (w : List (Event Nat)) :
        tall.run q w = (modular 2 5).run q (w.map three) := by
      induction w generalizing q with
      | nil => rfl
      | cons x xs ih =>
        cases q with
        | inr => simp
        | inl => exact ih _
    dsimp only at good bad initial
    rw [mapped] at good bad initial
    let feed := fun c => (modular 2 5).run (move c (.inl false)) [1,1,1,2]
    change feed (marker .afterOne) = .inr true at good
    change feed (marker .afterFive) = .inr false at bad
    change feed (marker .start) = .inr false at initial
    constructor <;> intro eq <;> rw [← eq] at good <;> simp_all
  · rintro ⟨first,second⟩
    refine ⟨fun c => resume (decide (c = marker .afterOne)),works ?_⟩
    intro k
    have same : decide (marker k = marker .afterOne) = markCut k := by
      rw [signal]
      cases k <;> simp [first,second]
    dsimp only
    rw [same]
    intro p b w d a h
    exact (transfers k).2.2 a h

#koto_audit signal_iff


/-- With no marker and three letters, count the first two yes votes
separately, then alternate. Only one and four use the special yes. -/
def counter : Observer (Fin 4) (Fin 3) where
  start := 0
  step q symbol :=
    if symbol = 2 then .inr false
    else if q = 1 then .inl 2
    else if symbol = 1 then .inr (q == 3)
    else .inl (if q = 0 then 1 else if q = 2 then 3 else 2)

def encode (e : Event Nat) : Fin 3 :=
  if !e.2 then 2 else if e.1.1 = 1 ∨ e.1.1 = 4 then 1 else 0

def carry : Bool ⊕ Bool → Fin 4 ⊕ Bool
  | .inl b => .inl (if b then 1 else 0)
  | .inr b => .inr b

theorem no_signal : Works small (counter.on encode) (fun _ => carry) := by
  have ok : Compile.Sound small (counter.on encode) (cuts.map point) carry := by
    apply (Compile.cells ..).mp
    rintro ((_ | _) | (_ | _)) <;> decide
  apply works
  intro k p b w d a h
  have mem : k ∈ cuts := by cases k <;> decide
  exact ok.2 _ (List.mem_map_of_mem (f := point) mem) a h

def Unmarked (n : Nat) :=
  ∃ (m : Observer (Fin n) (Fin 3)) (f : Event Nat → Fin 3)
    (move : Bool ⊕ Bool → Fin n ⊕ Bool), Works small (m.on f) (fun _ => move)

private theorem enlarge {n k : Nat} (le : n ≤ k) (ok : Unmarked n) : Unmarked k := by
  obtain ⟨m,f,move,h⟩ := ok
  let embed : Fin n ⊕ Bool → Fin k ⊕ Bool := Sum.map (Fin.castLE le) id
  let back := fun i : Fin k => if lt : i.val < n then (⟨i.val,lt⟩ : Fin n) else m.start
  let padded : Observer (Fin k) (Fin 3) :=
    ⟨m.start.castLE le,fun q x => embed (m.step (back q) x)⟩
  have run (q : Fin n ⊕ Bool) (w : List (Event Nat)) :
      (padded.on f).run (embed q) w = embed ((m.on f).run q w) := by
    induction w generalizing q with
    | nil => rfl
    | cons e w ih =>
      rcases q with q|b
      · have left : back (q.castLE le) = q := by simp [back,q.isLt]
        change (padded.on f).run (embed (m.step (back (q.castLE le)) (f e))) w = _
        rw [left]
        exact ih _
      · simp [embed]
  refine ⟨padded,f,embed ∘ move,?_⟩
  intro cut x g
  dsimp only [Function.comp_apply]
  rw [run,h cut x]
  rfl

/-- The minimum target memory, allowing the compiler to choose both
the ternary encoding and the transfer. Terminal answers cost no
waiting states. -/
theorem unmarked_iff (n : Nat) : Unmarked n ↔ 4 ≤ n := by
  constructor
  · intro ok
    by_cases le : n ≤ 3
    · obtain ⟨m,f,move,h⟩ := enlarge le ok
      have start : ∀ x, small.decideOn (events early (Guests.of x) x) = .inr (win x) := by
        intro x
        rw [← result x]
        exact scheduled.2 (play _ _).1
      exact False.elim (minimum (fun _ => ()) (fun _ => move)
        (machine early.length) (disclose (distance early)) m f start h rfl)
    · omega
  · exact fun le => enlarge le ⟨counter,encode,carry,no_signal⟩

#koto_audit no_signal
#koto_audit unmarked_iff

def unmarkedCode := emit (fun i : Fin 4 => i) Fin.val counter encode

theorem counter_lookup : Lookup unmarkedCode Fin.val 4 counter encode := by
  unfold Lookup
  decide

#koto_audit counter_lookup

private def index {n : Nat} : Fin n ⊕ Bool → Nat
  | .inl i => i.val
  | .inr b => n + b.toNat

private def transferTable (passed : Bool) :=
  states.map (index ∘ resume passed)

private def smallIndex : Bool ⊕ Bool → Nat
  | .inl b => b.toNat
  | .inr b => 2 + b.toNat

private def carryTable := states.map (index ∘ carry)

theorem transfer_lookup : ∀ p : Bool, ∀ q : Bool ⊕ Bool,
    (transferTable p)[smallIndex q]? =
      some (index (resume p q)) ∧
      carryTable[smallIndex q]? = some (index (carry q)) := by
  intro p q
  cases p <;> rcases q with (_|_)|(_|_) <;> decide

#koto_audit transfer_lookup

def exportTransfer (basePath : String) : IO Unit := do
  let transfer := Lean.Json.mkObj [
    ("unmarked", Lean.toJson unmarkedCode),
    ("carry", Lean.toJson carryTable),
    ("markers", Lean.toJson (cuts.map markCut)),
    ("resume", Lean.toJson [transferTable false,transferTable true])]
  IO.FS.writeFile (basePath ++ "-transfer.json") (transfer.compress ++ "\n")

/-- The owner reaches a boundary by committing the present members
of the scheduled prefix. Omitted slots have no placeholder. -/
def opening (k : Cut) (g : Guests) (x : Roster) : List Port :=
  (events (past k) g x).map fun (s,b) => .recv ((tables g).idxOf s.1 + 1) (.bool b)

def offset (k : Cut) (g : Guests) :=
  ((past k).filter fun s => (tables g).contains s.1).length

def Shared (o : OrderOfPlay) := o = .planned ∨ o = .shifted

private theorem opening_eq (o : OrderOfPlay) (ok : Shared o) (k : Cut) (g : Guests) (x : Roster) :
    (Ballot.words (config o g) (compact g x) 0).take (offset k g) = opening k g x := by
  rw [Ballot.projections (projects o g (compact g x)) ⟨0,by omega⟩]
  rcases ok with rfl|rfl <;> cases k <;> cases g <;> rfl

/-- Each advertised boundary is reachable on every roster. On any
run the number of commits suffices to establish the local prefix.
The owner needs no access to undisclosed player choices. -/
theorem reachable (o : OrderOfPlay) (ok : Shared o) (k : Cut) (g : Guests) (x : Roster) :
    let s := Ballot.game (config o g) (compact g x)
    (∃ w u, Buffered.Run one s w u ∧ (localWord 0 w).length = offset k g) ∧
      ∀ {w u}, Buffered.Run one s w u → (localWord 0 w).length = offset k g →
        localWord 0 w = opening k g x := by
  intro s
  have ref := runs o g (compact g x)
  have stopped : Stopped one (Ballot.finalRoom (config o g) (compact g x)) :=
    stopped_of_returns (fun _ => rfl)
  let whole := Ballot.words (config o g) (compact g x) 0
  have pre (p : List Port) : (∃ w u, Buffered.Run one s w u ∧ localWord 0 w = p) ↔ p <+: whole := by
    simpa using Support.observed_iff ref stopped ⟨0,by omega⟩ some p
  constructor
  · obtain ⟨w,u,h,eq⟩ := (pre _).mpr (List.take_prefix (offset k g) whole)
    rw [show whole.take (offset k g) = _ from opening_eq o ok k g x] at eq
    exact ⟨w,u,h,by simp [eq,opening,events,offset]⟩
  · intro w u h size
    obtain ⟨tail,eq⟩ := (pre _).mp ⟨w,u,h,rfl⟩
    rw [← opening_eq o ok,← size]
    change _ = whole.take _
    rw [← eq,List.take_left]

#koto_audit reachable

def redirect (o : OrderOfPlay) (g : Guests) (spent : Nat) (ref : Endpoint) : Endpoint :=
  { ref with peers := (config o g).referee.peers.drop spent }

def switchRoom (o : OrderOfPlay) (g : Guests) (spent : Nat)
    (u : Room (3*(tables g).length+1)) : Room (3*(tables g).length+1) :=
  { u with roles := fun i => if i.val = 0 then
      redirect o g spent (u.roles i) else u.roles i }

private theorem reroute (a b : OrderOfPlay) (src : Shared a) (dst : Shared b)
    (k : Cut) (g : Guests) (x : Roster) :
    let w := opening k g x
    (replayPorts (config a g).referee w).map (redirect b g w.length) =
      replayPorts (config b g).referee w := by
  let run := fun (o : OrderOfPlay) w => replayPorts (config o g).referee w
  have both : ∀ d c : Bool,
      let w := ((past k).filter fun s => (tables g).contains s.1).map fun s =>
        Port.recv ((tables g).idxOf s.1 + 1) (.bool (if s.1 = 5 then d else c))
      (run a w).map (redirect b g w.length) = run b w := by
    intro d c
    rcases src with rfl|rfl <;> rcases dst with rfl|rfl <;>
      cases k <;> cases g <;> cases d <;> cases c <;> rfl
  have eq := both (vote 5 (x 5)) (vote 1 (x 1))
  cases k <;> cases g <;> exact eq

/-- With any other roles arbitrarily far along, the actual prefix
can be replayed under the target plan by changing only future peers.
The queues, program counters and all non-referee roles stay in place. -/
theorem install (a b : OrderOfPlay) (src : Shared a) (dst : Shared b)
    (k : Cut) (g : Guests) (x : Roster) {w u}
    (path : Buffered.Run one (Ballot.game (config a g) (compact g x)) w u)
    (size : (localWord 0 w).length = offset k g) :
    Buffered.Run one (Ballot.game (config b g) (compact g x)) w
      (switchRoom b g (localWord 0 w).length u) := by
  have boundary := (reachable a src k g x).2 path size
  obtain ⟨legal,fifo,ports⟩ := (Buffered.run_iff ..).mp path
  apply (Buffered.run_iff ..).mpr
  refine ⟨legal,fifo,fun i => ?_⟩
  by_cases atRef : i.val = 0
  · have h := ports i
    rw [atRef,boundary] at h ⊢
    simp only [Ballot.game,atRef,ite_true,switchRoom] at h ⊢
    rw [← reroute a b src dst k g x,h]
    rfl
  · have h := ports i
    simp only [Ballot.game,atRef,ite_false,switchRoom] at h ⊢
    exact h

#koto_audit install

theorem first_reads (k : Cut) (g : Guests) (x : Roster) :
    (opening k g x).filterMap (see g) = events (past k) g x := by
  cases k <;> cases g <;> rfl

theorem remaining_word (o : OrderOfPlay) (ok : Shared o) (k : Cut) (x : Roster)
    (suffix : List (Slot Nat)) (split : plan o = past k ++ suffix) {w u z}
    (path : Buffered.Run one
      (Ballot.game (config o (Guests.of x)) (compact (Guests.of x) x)) w u)
    (size : (localWord 0 w).length = offset k (Guests.of x))
    (eq : localWord 0 (w ++ z) =
      Ballot.words (config o (Guests.of x)) (compact (Guests.of x) x) 0) :
    (localWord 0 z).filterMap (see (Guests.of x)) = events suffix (Guests.of x) x := by
  let g := Guests.of x
  have boundary := (reachable o ok k g x).2 path size
  have valid : o ≠ .original := by rcases ok with rfl|rfl <;> decide
  let y := compact g x
  let c := config o g
  have word : (Ballot.words c y 0).filterMap (see g) = events (plan o) g x :=
    (congrArg (List.filterMap (see g)) (Ballot.projections (projects o g y) ⟨0,by omega⟩)).trans
      (received o valid g x)
  have h := (congrArg (List.filterMap (see g)) eq).trans word
  have front : (localWord 0 w).filterMap (see g) = events (past k) g x := by
    rw [boundary,first_reads]
  have split_word : events (plan o) g x = events (past k) g x ++ events suffix g x := by
    rw [split]
    simp [events]
  rw [split_word] at h
  simp only [localWord,List.filterMap_append] at h front
  rw [front] at h
  exact List.append_cancel_left h

/-- Completion depends on the installed state and the suffix.
There is no requirement to reconstruct that state by running
the new observer from its own initial state. -/
theorem finish_room (o : OrderOfPlay) (ok : Shared o) (k : Cut) (x : Roster)
    (suffix : List (Slot Nat)) (split : plan o = past k ++ suffix) {w u z v}
    (path : Buffered.Run one
      (Ballot.game (config o (Guests.of x)) (compact (Guests.of x) x)) w u)
    (size : (localWord 0 w).length = offset k (Guests.of x))
    (follow : Buffered.Run one u z v) (new : Observer T (Event Nat)) (entry : T ⊕ Bool)
    (correct : new.run entry (events suffix (Guests.of x) x) = .inr (win x)) :
    let g := Guests.of x
    let target := Ballot.finalRoom (config o g) (compact g x)
    let verdict := new.run entry ((localWord 0 z).filterMap (see g))
    (∃ rest, Buffered.Run one v rest target) ∧
      (∀ b, verdict = .inr b → b = win x) ∧
      (Stopped one v → verdict = .inr (win x) ∧ v = target) := by
  intro g target verdict
  have installed := path.append follow
  let y := compact g x
  let c := config o g
  obtain ⟨_,ref,ports⟩ := runs o g y
  have done : Stopped one target := stopped_of_returns (fun _ => rfl)
  have finish (tail) (eq : localWord 0 (w ++ z ++ tail) = Ballot.words c y 0) :
      new.run verdict ((localWord 0 tail).filterMap (see g)) = .inr (win x) := by
    rw [List.append_assoc] at eq
    have rest := remaining_word o ok k x suffix split path size eq
    simp only [localWord,List.filterMap_append] at rest
    unfold verdict
    rw [← Observer.append]
    unfold localWord
    rw [rest]
    exact correct
  obtain ⟨tail,run,_,agree⟩ := complete_prefix installed ref done
  refine ⟨⟨tail,run⟩,?_,?_⟩
  · intro b decided
    have h := finish tail ((agree ⟨0,by omega⟩).trans (ports 0))
    rw [decided,Observer.done] at h
    exact Sum.inr.inj h
  · intro stopped
    obtain ⟨final,all⟩ := maximal_result installed stopped ref done
    exact ⟨finish [] (by rw [List.append_nil]; exact (all ⟨0,by omega⟩).trans (ports 0)),final⟩

#koto_audit finish_room

/-- Each finite continuation admits completion. Any published verdict
is correct. At a stopped room the observer has decided, every role has
returned and the queues are empty. -/
theorem continued {old : Observer S (Event Nat)} {new : Observer T (Event Nat)}
    {move : Cut → S ⊕ Bool → T ⊕ Bool} (correct : Works old new move)
    (k : Cut) (x : Roster) {w u z v}
    (path : Buffered.Run one
      (Ballot.game (config .planned (Guests.of x)) (compact (Guests.of x) x)) w u)
    (size : (localWord 0 w).length = offset k (Guests.of x))
    (follow : Buffered.Run one (switchRoom .shifted (Guests.of x) (localWord 0 w).length u) z v) :
    let g := Guests.of x
    let target := Ballot.finalRoom (config .shifted g) (compact g x)
    let entry := move k (old.decideOn ((localWord 0 w).filterMap (see g)))
    let verdict := new.run entry ((localWord 0 z).filterMap (see g))
    (∃ rest, Buffered.Run one v rest target) ∧
      (∀ b, verdict = .inr b → b = win x) ∧
      (Stopped one v → verdict = .inr (win x) ∧ v = target) := by
  intro g target entry verdict
  refine finish_room .shifted (Or.inr rfl) k x (future k) (by cases k <;> rfl)
    (install .planned .shifted (.inl rfl) (.inr rfl) k g x path size) size follow new entry ?_
  unfold entry
  rw [(reachable .planned (.inl rfl) k g x).2 path size,first_reads]
  exact correct k x

#koto_audit continued

end Koto.Regions.SixTables
