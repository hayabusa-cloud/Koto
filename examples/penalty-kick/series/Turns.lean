import Proof.RoleExecution
import Proof.RoleFIFO
import Proof.KernelRefinement

/-! For any finite horizon, build a typed computation for each participant
    before seeing its inputs. The deployed table remains cyclic. -/
namespace MatchTurns
open Koto Role Role.Execution
open BranchExecution (Event)
open Installed (Host)
open EndpointTarget (table actionTag)
open Sequence (Resource)

inductive View (g : Branch.Code) : Nat → List Bool → Branch.Program → Prop where
  | done : View g i [] (.pure .unit)
  | send : (table g)[i]? = some ⟨actionTag (.send (.bool bit)),j,j⟩ →
      View g j w b → View g i (true :: w) (.seq (.send (.bool bit)) b)
  | receive : (table g)[i]? = some ⟨7,j,k⟩ →
      View g j w yes → View g k w no → View g i (false :: w) (.receive yes no)

variable {g : Branch.Code} {i j k : Nat} {w : List Bool} {b : Branch.Program}
  {loans : Lifetime.Loans} {slots : Installed.Slots} {h u : Host}
  {events : List Event}

theorem View.typed (v : View g i w b) (held : List Resource) :
    Branch.Typed b ⟨held,some (session w)⟩ ⟨.unit,⟨held,some .end⟩⟩ := by
  induction v with
  | done => exact .pure
  | send _ _ rest => exact .seq .send rest
  | receive _ _ _ yes no => exact .receive .recv yes no

private theorem sendRow {bit : Bool}
    (step : target g ⟨true,false⟩ i = some (actionTag (.send (.bool bit)),j)) :
    (table g)[i]? = some ⟨actionTag (.send (.bool bit)),j,j⟩ := by
  obtain ⟨r,get,eq⟩ := Option.map_eq_some_iff.mp step
  rw [get]
  rw [EndpointTarget.fetch] at get
  obtain ⟨op,_,rfl⟩ := Option.map_eq_some_iff.mp get
  obtain ⟨tag,rfl⟩ := Prod.mk.inj eq
  rw [← tag]
  cases op with
  | ret | action => rfl
  | receive => cases bit <;> cases tag

private theorem unfoldWord {m : FIFO.Member} {xs : List FIFO.Slot}
    (ok : FIFO.Ready m i (xs.map FIFO.marker)) :
    ∃ b, View m.code i (xs.map Prod.fst) b := by
  induction xs generalizing i with
  | nil => exact ⟨_,.done⟩
  | cons slot xs ih =>
    rcases slot with ⟨_ | _,peer⟩
    · obtain ⟨x,left,lt⟩ := ok true
      obtain ⟨y,right,rt⟩ := ok false
      obtain ⟨a,ha⟩ := ih lt
      obtain ⟨b,hb⟩ := ih rt
      obtain ⟨r,get,eq⟩ := Option.map_eq_some_iff.mp left
      rw [target,get,Option.map_some,Option.some.injEq] at right
      obtain ⟨_,rfl⟩ := Prod.mk.inj right
      obtain ⟨tag,rfl⟩ := Prod.mk.inj eq
      refine ⟨_,.receive ?_ ha hb⟩
      rw [get,← tag]
      rfl
    · obtain ⟨_,_,step,rest⟩ := ok
      obtain ⟨_,view⟩ := ih rest
      exact ⟨_,.send (sendRow step) view⟩

/-- A pending call needs one available instruction but consumes none. -/
def needed : List Event → Nat
  | [] => 0
  | .host _ :: es => needed es
  | .poll _ r :: es =>
      if r.observation.control = .ok then needed es + 1 else max 1 (needed es)

def state (b : Branch.Program) (w : List Bool) (h : Host) : BranchExecution.State :=
  ⟨⟨b,⟨h.held,some (session w)⟩⟩,h.ledger⟩

private theorem action {a b : Sequence.Action} {r : Branch.Reply} {yes no : Nat}
    (row : (table g)[i]? = some ⟨actionTag b,yes,no⟩)
    (name : Installed.named slots b = true)
    (step : Installed.next (table g) slots i (.poll a r) = some j) :
    a = b ∧ (if r.observation.control = .ok then if r.value then yes else no else i) = j := by
  simp [Installed.next,row,guard,EndpointTarget.Row.next] at step
  split at step
  · rename_i eq
    exact ⟨Installed.action_eq eq.1 name eq.2.symm,Option.some.inj step⟩
  contradiction

private theorem one {a : Sequence.Action} {r : Branch.Reply}
    (v : View g i w b) (enough : needed (.poll a r :: events) ≤ w.length)
    (drive : Installed.next (table g) slots i (.poll a r) = some j)
    (obs : Installed.observe loans h (.poll a r) = some u) :
    ∃ x rest, View g j rest x ∧ needed events ≤ rest.length ∧
      BranchExecution.Step loans (state b w h) (.poll a r) (state x rest u) := by
  rcases r with ⟨⟨n,c⟩,bit⟩
  cases v with
  | done => simp [needed] at enough; split at enough <;> omega
  | send row tail =>
    obtain ⟨eq,dst⟩ := action (b := .send (.bool _)) row rfl drive
    subst a
    have same : h = u := by simpa [Installed.observe,Koto.Execution.retire] using obs
    subst u
    by_cases ok : c = .ok
    · subst c
      simp [needed] at enough dst
      subst_vars
      exact ⟨_,_,tail,enough,.commit .send rfl⟩
    · simp [needed,ok] at enough dst
      subst_vars
      exact ⟨_,_,.send row tail,Nat.le_trans (Nat.le_max_right _ _) enough,.wait ok⟩
  | receive row yes no =>
    obtain ⟨eq,dst⟩ := action (b := .recv .bool) row rfl drive
    subst a
    have same : h = u := by simpa [Installed.observe,Koto.Execution.retire] using obs
    subst u
    by_cases ok : c = .ok
    · subst c
      simp [needed] at enough
      cases bit <;> simp at dst <;> subst_vars
      · exact ⟨_,_,no,enough,.receive .recv⟩
      · exact ⟨_,_,yes,enough,.receive .recv⟩
    · simp [needed,ok] at enough dst
      subst_vars
      exact ⟨_,_,.receive row yes no,Nat.le_trans (Nat.le_max_right _ _) enough,.waitReceive ok⟩

theorem View.replay (v : View g i w b) (enough : needed events ≤ w.length)
    (drive : Installed.drive (table g) slots i events = some j)
    (owner : Installed.replay loans h events = some u) :
    ∃ x rest, View g j rest x ∧
      BranchExecution.Run loans (state b w h) events (state x rest u) := by
  induction events generalizing h w b i with
  | nil =>
    cases Option.some.inj drive
    cases Option.some.inj owner
    exact ⟨_,_,v,.nil⟩
  | cons e es ih =>
    obtain ⟨dst,move,steps⟩ := Option.bind_eq_some_iff.mp drive
    obtain ⟨z,obs,reports⟩ := Option.bind_eq_some_iff.mp owner
    cases e with
    | host ev =>
      cases Option.some.inj move
      simp only [Installed.observe] at obs
      split at obs
      · rename_i allow
        obtain ⟨l,step,rfl⟩ := Option.map_eq_some_iff.mp obs
        have ok : Koto.Execution.HostAllowed loans (state b w h).source.state ev := by
          cases ev <;> exact allow
        obtain ⟨_,_,last,run⟩ := ih v enough steps reports
        exact ⟨_,_,last,.cons (.host ok (Lifetime.advance_iff.mp step)) run⟩
      contradiction
    | poll a r =>
      obtain ⟨x,rest,next,count,step⟩ := one v enough move obs
      obtain ⟨_,_,last,run⟩ := ih next count steps reports
      exact ⟨_,_,last,.cons step run⟩

theorem View.depth (v : View g i w b) : b.depth = w.length := by
  induction v <;> simp_all [Branch.Program.depth]

private theorem bound {first last : BranchExecution.State}
    (seen : BranchExecution.Run loans first events last) :
    needed events ≤ first.source.program.depth := by
  induction seen with
  | nil => exact Nat.zero_le _
  | cons step _ ih =>
    cases step with
    | host => exact ih
    | commit => exact Nat.succ_le_succ ih
    | receive =>
      split at ih
      · exact Nat.succ_le_succ (Nat.le_trans ih (Nat.le_max_left _ _))
      · exact Nat.succ_le_succ (Nat.le_trans ih (Nat.le_max_right _ _))
    | wait pending | waitReceive pending =>
      simp only [needed,pending,ite_false,Branch.Program.depth] at ih ⊢
      omega

private theorem follow {s t : BranchExecution.State} {e : Event}
    (v : View g i w s.source.program) (step : BranchExecution.Step loans s e t) :
    ∃ j rest, Installed.next (table g) slots i e = some j ∧ View g j rest t.source.program := by
  cases step with
  | host => exact ⟨_,_,rfl,v⟩
  | commit =>
    cases v with
    | send row tail =>
      exact ⟨_,_,by simp [Installed.next,guard,row,Installed.named,EndpointTarget.Row.next],tail⟩
  | receive =>
    cases v with
    | receive row yes no =>
      split
      · exact ⟨_,_,by simp_all [Installed.next,guard,Installed.named,EndpointTarget.Row.next,actionTag],yes⟩
      · exact ⟨_,_,by simp_all [Installed.next,guard,Installed.named,EndpointTarget.Row.next,actionTag],no⟩
  | wait pending =>
    cases v with
    | send row tail =>
      exact ⟨_,_,by simp [Installed.next,guard,row,Installed.named,EndpointTarget.Row.next,pending],
        .send row tail⟩
  | waitReceive pending =>
    cases v with
    | receive row yes no =>
      exact ⟨_,_,by simp [Installed.next,guard,row,Installed.named,EndpointTarget.Row.next,pending,actionTag],
        .receive row yes no⟩

private theorem project {s t : BranchExecution.State} (v : View g i w s.source.program)
    (run : BranchExecution.Run loans s events t) :
    (∃ j, Installed.drive (table g) slots i events = some j) ∧
      Installed.replay loans (Installed.view s) events = some (Installed.view t) := by
  induction run generalizing i w with
  | nil => exact ⟨⟨_,rfl⟩,rfl⟩
  | cons step _ ih =>
    obtain ⟨j,rest,move,next⟩ := follow (slots := slots) v step
    obtain ⟨⟨dst,drive⟩,owner⟩ := ih next
    exact ⟨⟨dst,by rw [Installed.drive,move]; exact drive⟩,
      by rw [Installed.replay,Installed.projects step]; exact owner⟩

/-- Equal acceptance and rejection of every report, including reports that
    do not come from the installed program. The view fixes both input arms. -/
theorem View.exact (v : View g i w b) (slots : Installed.Slots) :
    (∃ last, BranchExecution.Run loans (state b w h) events last ∧ Installed.view last = u) ↔
    needed events ≤ w.length ∧ (∃ j, Installed.drive (table g) slots i events = some j) ∧
      Installed.replay loans h events = some u := by
  constructor
  · rintro ⟨last,run,rfl⟩
    have depth := bound run
    rw [show (state b w h).source.program.depth = w.length from v.depth] at depth
    exact ⟨depth,project v run⟩
  · rintro ⟨size,⟨j,drive⟩,owner⟩
    obtain ⟨_,_,_,run⟩ := v.replay size drive owner
    exact ⟨_,run,rfl⟩

def word (m : FIFO.Member) (turns : Nat) : List Bool :=
  (FIFO.copies m.slots turns).map Prod.fst

/-- The horizon and the checked member suffice to choose the entire
    program, including the unobserved continuation of each receive. -/
theorem unfoldTurns {m : FIFO.Member} (ok : FIFO.Checked m)
    (entry : FIFO.Entry m 0) (turns : Nat) :
    ∃ b, View m.code 0 (word m turns) b :=
  unfoldWord (FIFO.ready ok turns 0 entry)

variable {V W : Type} {P : Kernel.Program V} {codec : Kernel.Codec V}
  {gate : Kernel.Gate V W} {clock : Kernel.Clock W}

/-- A cyclic table and its finite unfolding execute the same report.
    The host and clock on the kernel side are the actual boundary values. -/
theorem View.kernel (v : View g i w b)
    (agree : codec.agrees P) (enough : needed events ≤ w.length)
    (drive : Installed.drive (table g) slots i events = some j)
    (owner : Installed.replay loans h events = some u) :
    ∃ x rest ls, View g j rest x ∧
      Kernel.Run P gate loans ⟨.active (Kernel.expand codec b),clock,h⟩ ls
        ⟨.active (Kernel.expand codec x),clock,u⟩ ∧
      ls.flatMap Kernel.Label.events = events ∧ (ls.map Kernel.Label.spent).sum = 0 ∧
      Installed.dispatch (table g) i (events.flatMap Event.replies) =
        some (j,(events.flatMap Event.replies).length) := by
  obtain ⟨x,rest,next,run⟩ := v.replay enough drive owner
  obtain ⟨ls,source,observed,spent⟩ :=
    Kernel.reflect_trace (g := gate) (t := clock) agree run
  exact ⟨x,rest,ls,next,source,observed,spent,Installed.erase_guards drive⟩


/-- A history belongs to the role when one finite unfolding admits it.
    The final host includes both retained handles and outstanding loans. -/
def Prefix (m : FIFO.Member) (loans : Lifetime.Loans) (h : Host)
    (events : List Event) (u : Host) : Prop :=
  ∃ turns b last, View m.code 0 (word m turns) b ∧
    BranchExecution.Run loans (state b (word m turns) h) events last ∧ Installed.view last = u

theorem length_word (m : FIFO.Member) (turns : Nat) :
    (word m turns).length = m.slots.length * turns := by
  simp only [word,List.length_map]
  induction turns with
  | zero => simp [FIFO.copies]
  | succ k ih => rw [FIFO.copies,List.length_append,ih,Nat.mul_succ,Nat.add_comm]

private theorem longEnough {m : FIFO.Member} (ok : FIFO.Checked m) (n : Nat) :
    n ≤ (word m n).length := by
  have checkWord := ok.1
  simp only [check,Bool.and_eq_true] at checkWord
  have positive : 0 < m.slots.length := by
    apply List.length_pos_iff.mpr
    intro empty
    have bad := checkWord.1.1.1.1
    rw [← ok.2.2,empty] at bad
    contradiction
  rw [length_word]
  exact Nat.le_mul_of_pos_left n positive

/-- No horizon in the statement on the worker side. Even a rejected
    report has a finite test. One turn per required bit always suffices. -/
theorem live_iff {m : FIFO.Member} (ok : FIFO.Checked m) (entry : FIFO.Entry m 0)
    (slots : Installed.Slots) (script : List Live.Command)
    (same : Live.polls script = polls events) :
    Prefix m loans h events u ↔
    (named slots events = true ∧
      (∃ last, Live.drive (m.code,0) script = some (offers events,last)) ∧
      Installed.replay loans h events = some u) := by
  obtain ⟨_,start⟩ := entry
  rw [← Role.Execution.replacement ok.1 start script same]
  constructor
  · rintro ⟨_,_,last,v,run,host⟩
    exact ((v.exact slots).mp ⟨last,run,host⟩).2
  · intro accepted
    obtain ⟨b,v⟩ := unfoldTurns ok ⟨_,start⟩ (needed events)
    obtain ⟨last,run,host⟩ := (v.exact slots).mpr ⟨longEnough ok _,accepted⟩
    exact ⟨_,_,last,v,run,host⟩

/-- Once a trace fits, every sufficient unfolding has the same decision
    and the very same owner. No branch is chosen by inspecting the trace. -/
theorem View.horizon {m : FIFO.Member} {turns : Nat} (v : View m.code 0 (word m turns) b) :
    (∃ last, BranchExecution.Run loans (state b (word m turns) h) events last ∧
      Installed.view last = u) ↔
    needed events ≤ (word m turns).length ∧ Prefix m loans h events u := by
  -- A turn has only sends and receives, so no release consults the schema.
  let slots : Installed.Slots := fun _ => .buffer
  rw [v.exact slots]
  constructor
  · rintro ⟨size,accepted⟩
    obtain ⟨last,run,host⟩ := (v.exact slots).mpr ⟨size,accepted⟩
    exact ⟨size,turns,b,last,v,run,host⟩
  · rintro ⟨size,_,_,last,other,run,host⟩
    exact ⟨size,((other.exact slots).mp ⟨last,run,host⟩).2⟩

#print axioms View.horizon
#print axioms live_iff

end MatchTurns
