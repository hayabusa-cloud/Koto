import Proof.RoleSimulation

/-! Exact histories for the executable interpreter and the installed
    worker. The interpreter can stop in the middle of a reduction sequence.
    The owner sees precisely the I/O subsequence, in the original order. -/
namespace Koto.Role.Recursive
open Koto.Role.Execution (initial)
open Sequence (Value)
open BranchExecution (Event)
open Installed (Host Slots)
open EndpointTarget (table)
open Kernel (Label Run execute)
open Observation (Path Weak Infinite)

variable {s : Spec} {g : Branch.Code} {es : Entries} {slots : Slots}
  {loans : Lifetime.Loans} {m u : Source} {w : Worker} {n : Nat}
  {ks : List Key} {h : Host} {events : List Event} {ls : List (Label Value Unit)}

def projected (ls : List (Label Value Unit)) := (ls.flatMap Label.events).map Notice.event

theorem simulate (ok : check s g es = true) (rel : Related s g es slots loans m w n)
    (run : Run (program s (keys es)) gate loans m ls u) :
    ∃ v k, Path (Dispatch slots loans) w (projected ls) v ∧ Related s g es slots loans u v k := by
  have law := ranked ok slots loans
  induction run generalizing w n with
  | nil => exact ⟨_,_,.nil,rel⟩
  | @cons x l y _ _ step _ ih =>
    cases l with
    | io e =>
      obtain ⟨_,_,act,next⟩ := law.forward (e := .event e) (u := y) rel step
      obtain ⟨_,_,path,last⟩ := ih next
      exact ⟨_,_,.cons act path,last⟩
    | silent | save | resume =>
      obtain ⟨_,_,next⟩ := law.decrease rel ⟨_,rfl,step⟩
      exact ih next

private theorem block (act : Weak (machine s ks loans) m (.event e) u) :
    ∃ ls, Run (program s ks) gate loans m ls u ∧ ls.flatMap Label.events = [e] := by
  generalize eq : Notice.event e = a at act
  induction act with
  | act step =>
    cases eq
    exact ⟨[.io e],.cons step .nil,rfl⟩
  | silent silent _ ih =>
    obtain ⟨l,empty,step⟩ := silent
    obtain ⟨_,run,one⟩ := ih eq
    exact ⟨_,.cons step run,by simp [empty,one]⟩

private theorem schedule (path : Path (Weak (machine s ks loans)) m (events.map Notice.event) u) :
    ∃ ls, Run (program s ks) gate loans m ls u ∧ ls.flatMap Label.events = events := by
  induction events generalizing m with
  | nil => cases path; exact ⟨[],.nil,rfl⟩
  | cons e events ih =>
    cases path with
    | cons act rest =>
      obtain ⟨_,one,head⟩ := block act
      obtain ⟨_,tail,eq⟩ := ih rest
      exact ⟨_,one.append tail,by simp [head,eq]⟩

theorem installed_iff {i : Nat} {v : Worker} :
    Path (Dispatch slots loans) ((g,i),h) (events.map Notice.event) v ↔
      ∃ j k, v = ((g,j),k) ∧ Installed.drive (table g) slots i events = some j ∧
        Installed.replay loans h events = some k := by
  induction events generalizing i h with
  | nil =>
    constructor
    · intro run; cases run; exact ⟨_,_,rfl,rfl,rfl⟩
    · rintro ⟨_,_,rfl,move,obs⟩
      cases Option.some.inj move
      cases Option.some.inj obs
      exact .nil
  | cons e rest ih =>
    constructor
    · intro path
      cases path with
      | cons step tail =>
        cases step with
        | event act obs =>
          obtain ⟨_,_,eq,driver,owner⟩ := ih.mp tail
          exact ⟨_,_,eq,by simp [Installed.drive,act,driver],by simp [Installed.replay,obs,owner]⟩
    · rintro ⟨j,k,eq,driver,owner⟩
      obtain ⟨_,act,tail⟩ := Option.bind_eq_some_iff.mp driver
      obtain ⟨_,obs,rest⟩ := Option.bind_eq_some_iff.mp owner
      exact .cons (.event act obs) (ih.mpr ⟨j,k,eq,tail,rest⟩)

/-- No trace, worker address or residual typing is an input to the
    interpreter. Every finite schedule preserves the source contract. -/
theorem soundness (ok : check s g es = true) (schema : Installed.fits slots s.owned)
    (ran : execute (program s (keys es)) gate loans (entry s (keys es)) ls = some u) :
    Sound s es slots loans u ∧ Kernel.Frontier (program s (keys es)) gate loans result u ∧
    ∃ j, Installed.drive (table g) slots 0 (ls.flatMap Label.events) = some j ∧
      Installed.replay loans (initial s) (ls.flatMap Label.events) = some u.host ∧
      Installed.dispatch (table g) 0 ((ls.flatMap Label.events).flatMap Event.replies) =
        some (j,((ls.flatMap Label.events).flatMap Event.replies).length) := by
  have rel := start ok schema loans
  have run := ((checked ok).execute_iff gate_valid rel.sound.1).mp ran
  obtain ⟨_,_,path,last⟩ := simulate ok rel run
  obtain ⟨_,_,rfl,driver,owner⟩ := installed_iff.mp path
  have valid := last.sound.1
  exact ⟨valid,valid.frontier,_,driver,run.account.2.2,Installed.erase_guards driver⟩

def Executes (s : Spec) (es : Entries) (loans : Lifetime.Loans) (events : List Event)
    (h : Host) : Prop :=
  ∃ ls u, execute (program s (keys es)) gate loans (entry s (keys es)) ls = some u ∧
    ls.flatMap Label.events = events ∧ u.host = h

/-- Both directions quantify over the same host, including live loans.
    A refusal excludes every possible placement of internal reductions. -/
theorem exact_iff (ok : check s g es = true) (schema : Installed.fits slots s.owned) :
    Executes s es loans events h ↔ (∃ j, Installed.drive (table g) slots 0 events = some j) ∧
      Installed.replay loans (initial s) events = some h := by
  constructor
  · rintro ⟨_,_,ran,rfl,rfl⟩
    obtain ⟨_,_,_,drive,replay,_⟩ := soundness ok schema ran
    exact ⟨⟨_,drive⟩,replay⟩
  · rintro ⟨⟨j,drive⟩,owner⟩
    have rel := start ok schema loans
    have path := installed_iff.mpr ⟨j,h,rfl,drive,owner⟩
    obtain ⟨_,_,walk,last⟩ := (ranked ok slots loans).lift_path rel path
    obtain ⟨_,run,events⟩ := schedule walk
    exact ⟨_,_,((checked ok).execute_iff gate_valid rel.sound.1).mpr run,events,last.sound.2⟩

theorem live_iff (ok : check s g es = true) (schema : Installed.fits slots s.owned)
    (script : List Live.Command) (same : Live.polls script = Execution.polls events) :
    Executes s es loans events h ↔ Execution.named slots events = true ∧
      (∃ last, Live.drive (g,0) script = some (Execution.offers events,last)) ∧
      Installed.replay loans (initial s) events = some h :=
  (exact_iff ok schema).trans
    (Execution.replacement ok (Execution.start (loans := loans) ok schema).1 script same)

/-- Changes remain visible, including an infinite stream of changes.
    The two runs need no bound on the number of turns or worker layouts. -/
theorem infinite (ok : check s g es = true) (schema : Installed.fits slots s.owned)
    (loans : Lifetime.Loans) (stream : Nat → Notice) :
    Infinite (Weak (machine s (keys es) loans)) (entry s (keys es)) stream ↔
      Infinite (Dispatch slots loans) ((g,0),initial s) stream :=
  (ranked ok slots loans).infinite (start ok schema loans) stream

end Koto.Role.Recursive
