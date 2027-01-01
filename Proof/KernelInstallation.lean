import Proof.KernelCorrespondence
import Proof.KernelSchedule
import Proof.ExecutionSoundness
import Proof.RoleSites

/-! Relate independent histories to an installed numeric endpoint.
    Both machines can change while an I/O owner retains its ledger. -/
namespace Koto.Kernel.Live
open BranchExecution (Event)
open Installed (Host Slots)
open Independent (Merge run actions reports)
open Sites (Command Worker Input Receipt label signal settle)
open Role.Sites (Call calls receipts)
open LiveRevision (Cursor Plan)
open EndpointTarget (table)

variable {V U Y W : Type} {I : Interface V} {P : Program V} {g : Gate V W}
  {ambient : W → Prop} {slots : Slots} {loans : Lifetime.Loans}
  {initial : List Sequence.Resource} {L : Layout V U} {tables : Nat → Program V}

private def call : Command V W → Option Call
  | .poll a r => some (a,r)
  | _ => none

def polls (cs : List (Command V W)) := cs.filterMap call

private def events (es : List (Input V W)) := (es.map label).flatMap Label.events

private theorem projections (es : List (Input V W)) :
    calls (events es) = polls (actions es) ∧ receipts (events es) = reports signal es := by
  induction es with
  | nil => exact ⟨rfl,rfl⟩
  | cons e es ih =>
    cases e with
    | inr => exact ⟨ih.1,congrArg (List.cons _) ih.2⟩
    | inl c =>
      cases c with
      | poll a r =>
        refine ⟨congrArg (List.cons _) ih.1,?_⟩
        change receipts (.poll a r :: events es) = _
        cases eq : Sites.release a r <;>
          simp [receipts,reports,Role.Sites.encode,Role.Sites.signal,signal,eq] at ih ⊢
        all_goals exact ih.2
      | _ => exact ih

/-- Insert the worker's administrative commands without disturbing
    either the placement of owner events or the order of polls. -/
private theorem align {cs : List (Command V W)} {io : List Event}
    (ok : polls cs = calls io) :
    ∃ es, Merge signal cs (receipts io) es ∧ events es = io := by
  suffices ∃ es, actions es = cs ∧ events es = io by
    obtain ⟨es,rfl,rfl⟩ := this
    rw [(projections es).2]
    exact ⟨es,Independent.projections ..,rfl⟩
  induction cs generalizing io with
  | nil =>
    induction io with
    | nil => exact ⟨[],rfl,rfl⟩
    | cons e _ ih =>
      cases e with
      | host h =>
        obtain ⟨es,a,b⟩ := ih ok
        exact ⟨.inr h :: es,a,congrArg (List.cons _) b⟩
      | poll => contradiction
  | cons c cs ih =>
    cases h : call c with
    | none =>
      obtain ⟨es,rfl,rfl⟩ := ih (by simpa [polls,h] using ok)
      exact ⟨.inl c :: es,rfl,by cases c <;> first | rfl | contradiction⟩
    | some p =>
      cases c <;> try contradiction
      rename_i a r
      induction io with
      | nil => contradiction
      | cons e io jh =>
        cases e with
        | host h =>
          obtain ⟨es,l,k⟩ := jh ok
          exact ⟨.inr h :: es,l,congrArg (List.cons _) k⟩
        | poll b s =>
          change (a,r) :: polls cs = (b,s) :: calls io at ok
          obtain ⟨⟨rfl,rfl⟩,tail⟩ := (List.cons.inj ok).imp_left Prod.mk.inj
          obtain ⟨es,rfl,rfl⟩ := ih tail
          exact ⟨.inl (.poll a r) :: es,rfl,rfl⟩

variable {κ : Codec V} {d : Row} {out : Sequence.Result} {t : Clock W}
  {s : Layout.Schedule V W U Y} {start : LiveRevision.Cursor} {io : List Event}

/-- The common source state witnesses agreement. Neither implementation
    needs it to run. A cursor can be ahead by up to two silent steps. -/
def Paired (I : Interface V) (P : Program V) (ambient : W → Prop)
    (slots : Slots) (loans : Lifetime.Loans) (initial : List Sequence.Resource)
    (κ : Codec V) (d : Row) (out : Sequence.Result) (t : Clock W) (L : Layout V U)
    (u : Worker U W) (v : Host) (cursor : Cursor) : Prop :=
  ∃ m, Corresponds I P ambient slots loans initial (κ.port d out) L m (u,v) ∧
    InstalledAt P κ t slots out m cursor

local notation "A" => Paired I P ambient slots loans initial κ d out t

/-- Generate the initial table at the finite residual. The worker can
    already have experienced method and representation changes. -/
theorem install (b : Branch.Program)
    (h : Corresponds I P ambient slots loans initial (κ.port d out) L
      ⟨.active (expand κ b),t,v⟩ (u,v)) :
    A L u v ⟨Installed.layout b 0,0⟩ := by
  obtain ⟨_,state,phys,body⟩ := h.safe
  have ready : Installed.Ready slots (Installed.layout b 0) 0 ⟨⟨b,state⟩,v.ledger⟩ out :=
    ⟨Branch.check_iff.mpr ⟨phys.wf,expand_iff.mp body⟩,phys.schema,
      Branch.matchCode_sound (Installed.layout_checked b)⟩
  have held : v.held = state.owned := phys.held
  refine ⟨_,h,_,_,_,ready,⟨_,0,?_,.ready,by decide⟩,.refl ready.2.2⟩
  cases v
  simp_all only [Installed.view]

/-- Forward execution keeps the actual final worker and ledger paired
    with the new cursor. The erased arrays consume one input per poll. -/
theorem handoff (base : Guarded word I P) (gate : g.Valid I ambient) (agree : κ.agrees P)
    (ok : A L u v start) (updates : ∀ i < (s.commands L).length, Joint.Update I P (tables i))
    (plan : Plan start.code io) (same : polls (s.commands L) = calls io)
    (played : s.playWith g L tables u = some y)
    (owner : run (settle loans) v (receipts io) = some h) :
    ∃ dst, plan.play slots start.pc = some dst ∧ A (s.last L) y h dst ∧
      plan.erase.run (table start.code).toArray start.pc =
        some ((table dst.code).toArray,dst.pc,(io.flatMap Event.replies).length) := by
  obtain ⟨m,work,atStart⟩ := ok
  obtain ⟨es,merge,rfl⟩ := align same
  obtain ⟨n,r,next,_⟩ := soundness base gate updates work merge played owner
  obtain ⟨dst,play,_,cost,atEnd⟩ := Kernel.handoff agree atStart r.executes plan
  exact ⟨dst,play,⟨n,next,atEnd⟩,cost⟩

/-- A checked numeric run also determines a possible worker execution.
    The new layout and the sequence of method tables can be chosen in
    advance. Only the proof reconstructs the missing internal commands. -/
theorem restore (base : Guarded word I P) (gate : g.Valid I ambient) (agree : κ.agrees P)
    (ok : A L u v start) (updates : ∀ i, Joint.Update I P (tables i))
    (plan : Plan start.code io) (play : plan.play slots start.pc = some dst)
    (owner : run (settle loans) v (receipts io) = some h) (M : Layout V Y) :
    ∃ (s : Layout.Schedule V W U Y) (y : Worker Y W), s.last L = M ∧ polls (s.commands L) = calls io ∧
      s.playWith g L tables u = some y ∧ A M y h dst := by
  obtain ⟨m,work,atStart⟩ := ok
  have held : m.host = v := congrArg (fun z => z.2.2) (work.read_eq base)
  rw [← Role.Sites.owner,← held] at owner
  obtain ⟨ls,n,ran,rfl,last,atEnd⟩ :=
    Kernel.resume_source (g := g) agree atStart plan play owner
  let es := ls.map Sites.encode
  let s : Layout.Schedule V W U Y := .move M (issue M (actions es))
  have cmds : s.commands L = actions es := issue_commands M _
  have layout : s.last L = M := by
    suffices ∀ cs : List (Command V W), (issue M cs).last M = M from this _
    intro cs
    induction cs with
    | nil => rfl
    | cons _ _ ih => exact ih
  have labels : es.map label = ls := by
    rw [show es = ls.map Sites.encode from rfl,List.map_map,
      show label ∘ Sites.encode = (id : Label V W → _) from funext Sites.decode_encode,List.map_id]
  have merge : Merge signal (s.commands L) (reports signal es) es := by
    rw [cmds]; exact Independent.projections ..
  have law := execution base gate s (tables := tables) (fun i _ => updates i) work merge
  rw [labels,ran,layout,← (projections es).2,← held,← Role.Sites.owner] at law
  unfold events at law
  rw [labels,owner] at law
  generalize played : s.playWith g L tables u = p at law
  cases p with
  | none => cases law
  | some y =>
    simp only [pair,Option.bind_some,Option.map_some] at law
    cases law with
    | both next =>
      refine ⟨s,y,layout,?_,?_,n,next,atEnd⟩
      · rw [cmds,← (projections es).1,events,labels]
      · exact played

/-- Compare just the two implementations. Match action names and replies
    at the worker and receipts at the owner. There is no shared trace of
    silent reductions, resume commands or representation changes. -/
theorem futures (base : Guarded word I P) (gate : g.Valid I ambient) (agree : κ.agrees P)
    (ok : A L u v start) (updates : ∀ i, Joint.Update I P (tables i))
    (plan : Plan start.code io) (h : Host) (M : Layout V Y) :
    ((∃ (s : Layout.Schedule V W U Y), s.last L = M ∧ polls (s.commands L) = calls io ∧
        (s.playWith g L tables u).isSome) ∧ run (settle loans) v (receipts io) = some h) ↔
      (plan.play slots start.pc).isSome ∧ Installed.replay loans v io = some h := by
  rw [Role.Sites.owner]
  constructor
  · rintro ⟨⟨s,_,same,played⟩,owner⟩
    obtain ⟨_,work⟩ := Option.isSome_iff_exists.mp played
    obtain ⟨dst,play,_⟩ := handoff base gate agree ok (fun i _ => updates i) plan same work owner
    exact ⟨Option.isSome_iff_exists.mpr ⟨dst,play⟩,owner⟩
  · rintro ⟨numeric,owner⟩
    obtain ⟨_,play⟩ := Option.isSome_iff_exists.mp numeric
    obtain ⟨s,y,last,same,played,_⟩ := restore base gate agree ok updates plan play owner M
    exact ⟨⟨s,last,same,Option.isSome_iff_exists.mpr ⟨y,played⟩⟩,owner⟩

def ticks (n : Nat) : Layout.Schedule V W U U :=
  match n with
  | 0 => .done
  | k+1 => .issue .tick (ticks k)

private theorem tick_merge (L : Layout V U) (k : Nat) :
    Merge signal ((ticks (W := W) k).commands L) ([] : List Receipt) (List.replicate k (.inl .tick)) := by
  induction k with
  | zero => exact .nil
  | succ _ ih =>
    rw [List.replicate_succ]
    exact .worker rfl ih

private theorem tick_last (L : Layout V U) (k : Nat) : (ticks (W := W) k).last L = L := by
  induction k with
  | zero => rfl
  | succ _ ih => exact ih

private theorem silent_preserves {m n : Node V W} (ok : InstalledAt P κ t slots out m start)
    (ran : execute P g loans m (List.replicate k .silent) = some n) :
    InstalledAt P κ t slots out n start := by
  induction k generalizing m with
  | zero => cases Option.some.inj ran; exact ok
  | succ k ih =>
    rw [List.replicate_succ,execute] at ran
    obtain ⟨_,step,tail⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨_,_,_,ready,cut,same⟩ := ok
    exact ih ⟨_,_,_,ready,project_control cut rfl step,same⟩ tail

private theorem value {m : Node V W} (ok : InstalledAt P κ t slots out m start)
    (returned : Relational.read P id m = (.returned x,t,h)) :
    m = ⟨.active (.ret (.lit x)),t,h⟩ := by
  obtain ⟨_,_,s,_,⟨p,n,rfl,aligned,_⟩,_⟩ := ok
  cases aligned with
  | step move => simp [Relational.read,move.inspect] at returned
  | ready =>
    cases eq : s.source.program <;>
      simp [Relational.read,eq,expand,inspect,Atom.read] at returned
    rw [← returned.1,← returned.2]
    rfl

/-- The installed result is exactly what the cached worker can return
    within two ticks, without a poll, a resume or any owner event. -/
theorem returned (base : Guarded word I P) (gate : g.Valid I ambient)
    (ok : A L u v start) (updates : ∀ i < 2, Joint.Update I P (tables i)) :
    start.code[start.pc]? = some (.ret x) ↔
      ∃ k ≤ 2, ((ticks k).playWith g L tables u).map L.observe =
        some (.returned (κ.encode x),t) := by
  obtain ⟨m,work,atStart⟩ := ok
  have host : m.host = v := congrArg (fun z => z.2.2) (work.read_eq base)
  rw [atStart.returned (g := g) (loans := loans),host]
  apply exists_congr
  intro k
  apply and_congr_right
  intro bound
  have merge := tick_merge (W := W) L k
  have size : ((ticks (W := W) k).commands L).length = k := by
    rw [← merge.unique.1,actions,List.filterMap_replicate]
    exact List.length_replicate
  have law := execution base gate _ (tables := tables)
    (fun i range => updates i (Nat.lt_of_lt_of_le range (by rw [size]; exact bound))) work merge
  rw [List.map_replicate,tick_last] at law
  simp only [run,pair] at law
  change Relational.Match _
    (execute P g loans m (List.replicate k .silent))
    (((ticks k).playWith g L tables u).bind fun y => some (y,v)) at law
  generalize ran : execute P g loans m (List.replicate k .silent) = a,
    (ticks k).playWith g L tables u = b at law ⊢
  cases b with
  | none => cases law; simp
  | some y =>
    simp only [Option.bind_some] at law
    cases law with
    | @both n _ next =>
      have readout := next.read_eq base
      constructor
      · rintro eq
        cases Option.some.inj eq
        have view := congrArg (fun z => (z.1,z.2.1)) readout
        exact congrArg some view.symm
      · intro eq
        have align := silent_preserves atStart ran
        rw [show L.observe y = _ from Option.some.inj eq] at readout
        exact congrArg some (value align readout)

/-- Starting from source acceptance, derive both the specialization and
    the table. The source contract covers every checked replacement plan,
    including the concrete array execution and each returned value. -/
theorem compile (accepted : Surface.check p reserved a = some out)
    (world : ambient t.world) (fits : Installed.fits slots a.owned)
    (I : Interface V) (P : Program V) (κ : Codec V) (d : Row) (L : Layout V U)
    (loans : Lifetime.Loans) :
    ∃ b, Surface.specialize p [] = some b ∧
      LiveRevision.Correct p a out (Installed.layout b 0) ∧
      Paired I P ambient slots loans a.owned κ d out t L
        (L.launch P ⟨.active (expand κ b),t,⟨a.owned,{}⟩⟩) ⟨a.owned,{}⟩
        ⟨Installed.layout b 0,0⟩ := by
  obtain ⟨wf,body⟩ := Surface.check_iff.mp accepted
  obtain ⟨b,spec⟩ := body.specializable Surface.EnvModels.empty
  have tree := Surface.specialize_iff.mpr spec
  have typed := (Branch.check_iff.mp (Surface.checked_specializes accepted tree)).2
  refine ⟨b,tree,LiveRevision.source accepted tree (Installed.layout_checked b),install b ?_⟩
  have closed : Typed I [] d a (expand κ b) (κ.port d out).result out.state :=
    expand_iff.mpr typed
  have cut : Joint.Cut (Joint.uniform Eq I) ambient slots loans a.owned
      ((Joint.graph Eq).port (κ.port d out))
      ⟨.active (expand κ b),t,⟨a.owned,{}⟩⟩ ⟨.active (expand κ b),t,⟨a.owned,{}⟩⟩ :=
    .atCut world (Physical.start wf fits) (.active (Joint.diagonal_iff.mpr closed))
  exact .cached (.refl I P) cut (L.start P _)

end Koto.Kernel.Live
