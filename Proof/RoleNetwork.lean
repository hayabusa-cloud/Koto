import Proof.RoleLive
import Proof.Link

/-! One schedule of complete, synchronous turns for a closed set of roles. -/
namespace Koto.Role.Network
open Link (Event Port)

structure Member where
  code : Branch.Code
  ports : List (Bool × Nat)

abbrev Round := List Event
abbrev Positions := List Nat

private def port : Port → Option ((Bool × Nat) × Poll × Nat)
  | .send j (.bool b) => some ((true,j), ⟨true,false⟩, if b then 5 else 4)
  | .recv j (.bool b) => some ((false,j), ⟨true,b⟩, 7)
  | _ => none

/-- Reconstruct a participant's committed replies from shared events. -/
def turn (member : Member) (i pc : Nat) (events : Round) : Option Nat := do
  let localPorts ← (events.filterMap (·.port i)).mapM port
  guard (!member.ports.isEmpty && localPorts.map Prod.fst == member.ports)
  let (offers,next) ← run (target member.code) pc (localPorts.map (·.2.1))
  guard (offers == localPorts.map (·.2.2))
  return next

def round (net : List Member) (pos : Positions) (events : Round) : Option Positions := do
  guard (events.all (·.legal net.length) && net.length == pos.length && !net.isEmpty)
  (List.range net.length).mapM fun i => do
    turn (← net[i]?) i (← pos[i]?) events

def execute (net : List Member) (pos : Positions) : List Round → Option Positions
  | [] => some pos
  | w :: ws => (round net pos w).bind (fun ps => execute net ps ws)

theorem execute_append (net : List Member) (pos : Positions) (xs ys : List Round) :
    execute net pos (xs ++ ys) =
      (execute net pos xs).bind (fun ps => execute net ps ys) := by
  induction xs generalizing pos with
  | nil => rfl
  | cons x xs ih => simp [execute, ih, Option.bind_assoc]

def repeatRounds (cycle : List Round) : Nat → List Round
  | 0 => []
  | n+1 => cycle ++ repeatRounds cycle n

def initial (net : List Member) := List.replicate net.length 0

def check (net : List Member) (lead cycle : List Round) (atCycle : Positions) : Bool :=
  !cycle.isEmpty && execute net (initial net) lead == some atCycle &&
    execute net atCycle cycle == some atCycle

theorem recurring {net : List Member} {lead cycle : List Round} {pos : Positions}
    (h : check net lead cycle pos = true) (n : Nat) :
    cycle ≠ [] ∧ execute net (initial net) (lead ++ repeatRounds cycle n) = some pos := by
  simp [check] at h
  refine ⟨h.1.1, ?_⟩
  rw [execute_append, h.1.2]
  change execute net pos (repeatRounds cycle n) = some pos
  induction n with
  | zero => rfl
  | succ n ih => rw [repeatRounds, execute_append, h.2]; exact ih

/-- The local poll and expected offer at each rendezvous, in wire order. -/
def project (i : Nat) (schedule : List Round) : List (Poll × Nat) :=
  schedule.flatMap fun events => ((events.filterMap (·.port i)).filterMap port).map Prod.snd

private theorem mapped {α β : Type} {xs : List α} {ys : List β}
    {f : α → Option β} (h : xs.mapM f = some ys) :
    xs.filterMap f = ys ∧ ∀ (i : Nat) x, xs[i]? = some x →
      ∃ y, ys[i]? = some y ∧ f x = some y := by
  induction xs generalizing ys with
  | nil => simp at h; simp [← h]
  | cons x rest ih =>
    cases head : f x with
    | none => simp [List.mapM_cons,head] at h
    | some y =>
      cases tail : rest.mapM f with
      | none => simp [List.mapM_cons,head,tail] at h
      | some zs =>
        simp [List.mapM_cons,head,tail] at h
        subst ys
        obtain ⟨eq,hit⟩ := ih tail
        refine ⟨by simp [head,eq],?_⟩
        rintro (_|i) v found
        · simp at found; subst v; exact ⟨y,rfl,head⟩
        · exact hit i v found

private theorem projected_turn {m : Member} {i pc dst : Nat} {events : Round}
    (h : turn m i pc events = some dst) :
    run (target m.code) pc ((project i [events]).map Prod.fst) =
      some ((project i [events]).map Prod.snd,dst) := by
  simp [turn,Option.bind_eq_some_iff,guard] at h
  obtain ⟨_,hp,_,hs⟩ := h
  simpa [project,(mapped hp).1,Function.comp_def] using hs

private theorem projected_round {net : List Member} {pos next : Positions}
    {i pc : Nat} {m : Member} {events : Round}
    (h : round net pos events = some next) (member : net[i]? = some m)
    (start : pos[i]? = some pc) :
    ∃ dst, next[i]? = some dst ∧
      run (target m.code) pc ((project i [events]).map Prod.fst) =
        some ((project i [events]).map Prod.snd,dst) := by
  simp [round,Option.bind_eq_some_iff,guard] at h
  have idx := (List.getElem?_eq_some_iff.mp member).choose
  obtain ⟨dst,atNext,step⟩ := (mapped h.2).2 i i (List.getElem?_range idx)
  exact ⟨dst,atNext,projected_turn (by simpa [member,start] using step)⟩

theorem run_append {g : Branch.Code} {i j k : Nat}
    {qs rs : List Poll} {xs ys : List Nat}
    (first : run (target g) i qs = some (xs,j))
    (last : run (target g) j rs = some (ys,k)) :
    run (target g) i (qs ++ rs) = some (xs ++ ys,k) := by
  induction qs generalizing i xs with
  | nil =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj first)
    exact last
  | cons q qs ih =>
    obtain ⟨_,_,_,step,tail,rfl⟩ := Live.run_cons first
    simp [run,step,ih tail]

/-- Extract a local execution from the shared event word, including
the address actually reached by that member of the original network. -/
theorem projected {net : List Member} {pos next : Positions}
    {i pc : Nat} {m : Member} {schedule : List Round}
    (h : execute net pos schedule = some next) (member : net[i]? = some m)
    (start : pos[i]? = some pc) :
    ∃ dst, next[i]? = some dst ∧
      run (target m.code) pc ((project i schedule).map Prod.fst) =
        some ((project i schedule).map Prod.snd,dst) := by
  induction schedule generalizing pos pc with
  | nil =>
    cases Option.some.inj h
    exact ⟨pc,start,rfl⟩
  | cons events rest ih =>
    obtain ⟨middle,first,tail⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,atMiddle,step⟩ := projected_round first member start
    obtain ⟨dst,stop,more⟩ := ih tail atMiddle
    exact ⟨dst,stop,by simpa [project] using run_append step more⟩

/-- Every poll agrees with the original source. The committed offers
are precisely the transfers assigned to this participant. -/
def Plays (s : Spec) (g : Branch.Code) (word : List (Poll × Nat))
    (script : List Live.Command) : Prop :=
  let qs := Live.polls script
  ∃ ops last p, Live.drive (g,0) script = some (ops,last) ∧
    run (source s) (.again s.start) qs = some (ops,p) ∧
    ((qs.zip ops).filter (·.1.commit)).map Prod.snd = word.map Prod.snd ∧
    ops.length = qs.length

/-- Changes and retries preserve a projected word of commits. -/
theorem live_of_run {s : Spec} {g : Branch.Code} {es : Entries} {dst : Nat}
    {word : List (Poll × Nat)} (checked : Role.check s g es = true)
    (original : run (target g) 0 (word.map Prod.fst) = some (word.map Prod.snd,dst))
    (script : List Live.Command)
    (input : (Live.polls script).filter (·.commit) = word.map Prod.fst) :
    Plays s g word script := by
  obtain ⟨ops,p,_,src,code,_⟩ := preserves checked (Live.polls script)
  obtain ⟨last,runLive⟩ := Live.replay script code
  have reduced := Live.commits code
  rw [input] at reduced
  exact ⟨ops,last,p,runLive,src,(Prod.mk.inj (Option.some.inj
    (reduced.symm.trans original))).1,poll_count src⟩

/-- A linked schedule tolerates independent changes even in the
middle of a turn. Only the committed polls are fixed by the link. -/
theorem live {net : List Member} {lead cycle : List Round} {pos : Positions}
    {s : Spec} {g : Branch.Code} {es : Entries} {i : Nat}
    (link : check net lead cycle pos = true)
    (member : net[i]?.map Member.code = some g) (checked : Role.check s g es = true)
    (n : Nat) (script : List Live.Command)
    (input : (Live.polls script).filter (·.commit) =
      (project i (lead ++ repeatRounds cycle n)).map Prod.fst) :
    Plays s g (project i (lead ++ repeatRounds cycle n)) script := by
  obtain ⟨m,hit,rfl⟩ := Option.map_eq_some_iff.mp member
  have idx := (List.getElem?_eq_some_iff.mp hit).choose
  obtain ⟨_,_,original⟩ := projected (recurring link n).2 hit
    (show (initial net)[i]? = some 0 by simp [initial,idx])
  exact live_of_run checked original script input

end Koto.Role.Network
