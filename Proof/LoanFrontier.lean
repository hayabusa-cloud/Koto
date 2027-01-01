import Proof.EndpointReplacement
import Proof.Conservativity

/-! A residual finite endpoint determines which of an outstanding request's
    loans can first prevent a commit. Terminal reports retain their request
    identity. Fresh admissions use the ordinary physical loan contract. -/
namespace Koto.LoanFrontier

open Sequence (Action Resource)
open Branch (Program)
open Lifetime (Key Loans)
open BranchExecution (Event State Step Run)

private def blocks (held : List Resource) : Action → Bool
  | .release r => decide (r ∈ held)
  | _ => false

/-- Each branch contributes at most its first release of a held resource.
    Shared members of the resulting list represent a single obligation. -/
def frontier (held : List Resource) : Program → List Resource
  | .pure _ => []
  | .seq (.release r) tail => if r ∈ held then [r] else frontier held tail
  | .seq _ tail => frontier held tail
  | .receive yes no => frontier held yes ++ frontier held no

private def Agrees (left right : List Resource) : Program → Prop
  | .pure _ => True
  | .seq a p => blocks left a = blocks right a ∧ (blocks left a = false → Agrees left right p)
  | .receive yes no => Agrees left right yes ∧ Agrees left right no

theorem subset (held : List Resource) (p : Program) : frontier held p ⊆ held := by
  induction p with
  | pure => simp [frontier]
  | seq a p ih =>
    cases a with
    | release r => by_cases h : r ∈ held <;> simp_all [frontier]
    | _ => exact ih
  | receive _ _ iy ino => simpa [frontier] using And.intro iy ino

private theorem narrow {small large : List Resource} (p : Program)
    (enough : frontier large p ⊆ small) (included : small ⊆ large) : Agrees large small p := by
  induction p with
  | pure => trivial
  | seq a p ih =>
    cases a with
    | release r =>
      by_cases h : r ∈ large
      · have keep : r ∈ small := enough (by simp [frontier,h])
        simp [Agrees,blocks,h,keep]
      · have miss : r ∉ small := fun m => h (included m)
        simpa [Agrees,blocks,h,miss] using ih (by simpa [frontier,h] using enough)
    | _ => exact ⟨rfl,fun _ => ih enough⟩
  | receive _ _ iy ino =>
    exact ⟨iy (fun _ m => enough (List.mem_append_left _ m)),
           ino (fun _ m => enough (List.mem_append_right _ m))⟩

/-- A caller supplies one successful reply per poll, choosing a Boolean at
    each receive. The test observes whether the entire prefix can commit. -/
def permits (held : List Resource) (p : Program) : List Bool → Bool
  | [] => true
  | b :: rest => match p with
    | .pure _ => false
    | .seq a q => !blocks held a && permits held q rest
    | .receive yes no => permits held (if b then yes else no) rest

private theorem agrees_tests (p : Program) : Agrees left right p ↔
    ∀ bs, permits left p bs = permits right p bs := by
  induction p with
  | pure => exact ⟨fun _ bs => by cases bs <;> rfl, fun _ => trivial⟩
  | seq a p ih =>
    constructor
    · rintro ⟨head,tail⟩ bs
      cases bs with
      | nil => rfl
      | cons b bs =>
        cases h : blocks left a <;> simp [permits,← head,h]
        exact ih.mp (tail h) bs
    · intro tests
      have head : blocks left a = blocks right a := by
        simpa [permits] using tests [true]
      refine ⟨head,fun h => ih.mpr (fun bs => ?_)⟩
      simpa [permits,← head,h] using tests (true::bs)
  | receive yes no iy ino =>
    constructor
    · rintro ⟨y,n⟩ bs
      cases bs with
      | nil => rfl
      | cons b bs => cases b <;> simp [permits,iy.mp y,ino.mp n]
    · intro h
      exact ⟨iy.mpr (fun bs => by simpa [permits] using h (true::bs)),
             ino.mpr (fun bs => by simpa [permits] using h (false::bs))⟩

private theorem agrees_members (p : Program) (eq : Agrees left right p) :
    ∀ r, r ∈ frontier left p ↔ r ∈ frontier right p := by
  induction p with
  | pure => simp [frontier]
  | seq a p ih =>
    obtain ⟨head,tail⟩ := eq
    cases a with
    | release x =>
      by_cases h : x ∈ left
      · have g : x ∈ right := by simpa [blocks,h] using head.symm
        simp [frontier,h,g]
      · have g : x ∉ right := by simpa [blocks,h] using head.symm
        simpa [frontier,h,g] using ih (tail (by simp [blocks,h]))
    | _ => exact ih (tail rfl)
  | receive _ _ iy ino =>
    simp only [frontier,List.mem_append]
    exact fun r => or_congr (iy eq.1 r) (ino eq.2 r)

private theorem agrees_iff (p : Program) : Agrees left right p ↔
    ∀ r, r ∈ frontier left p ↔ r ∈ frontier right p := by
  refine ⟨agrees_members p, fun same => (agrees_tests p).mpr (fun bs => ?_)⟩
  let f := frontier left p
  have a : Agrees left f p := narrow p (fun _ m => m) (subset left p)
  have b : Agrees right f p := narrow p (fun r m => (same r).mpr m)
    (fun r m => subset right p ((same r).mp m))
  exact ((agrees_tests p).mp a bs).trans ((agrees_tests p).mp b bs).symm

theorem same_tests_iff (p : Program) (left right : List Resource) :
    (∀ bs, permits left p bs = permits right p bs) ↔
      ∀ r, r ∈ frontier left p ↔ r ∈ frontier right p :=
  (agrees_tests p).symm.trans (agrees_iff p)

/-- Some receive path can reach a return while this request remains pending. -/
def canReturn (held : List Resource) : Program → Bool
  | .pure _ => true
  | .seq a p => !blocks held a && canReturn held p
  | .receive yes no => canReturn held yes || canReturn held no

theorem composition (p q : Program) (held : List Resource) (r : Resource) :
    r ∈ frontier held (p.then q) ↔ r ∈ frontier held p ∨
      (canReturn held p = true ∧ r ∈ frontier held q) := by
  induction p with
  | pure => simp [Program.then,frontier,canReturn]
  | seq a p ih =>
    cases a with
    | release x => by_cases h : x ∈ held <;> simp_all [Program.then,frontier,canReturn,blocks]
    | _ => simpa [Program.then,frontier,canReturn,blocks] using ih
  | receive _ _ iy ino =>
    simp only [Program.then,frontier,List.mem_append,iy,ino,canReturn,Bool.or_eq_true]
    grind

private structure Tracks (left right : Loans) (s : State) : Prop where
  live : ∀ k ∈ s.lifetime.live, Agrees (left k) (right k) s.source.program
  fresh : ∀ k, k ∉ s.lifetime.issued → left k = right k

private theorem transport_step {left right : Loans} {s next : State} {event : Event}
    (eq : Tracks left right s) (step : Step left s event next) :
    Step right s event next ∧ Tracks left right next := by
  cases step with
  | host allowed change =>
    cases change with
    | @admit k l unused fresh =>
      have h := eq.fresh k unused
      refine ⟨.host (by simpa only [Execution.HostAllowed,← h] using allowed)
        (.admit unused (by simpa only [← h] using fresh)), ⟨?_,?_⟩⟩
      · intro i m
        rcases List.mem_cons.mp m with rfl | old
        · apply (agrees_tests _).mpr
          simp only [h,implies_true]
        · exact eq.live i old
      · exact fun i free => eq.fresh i (fun m => free (List.mem_cons_of_mem _ m))
    | result h => exact ⟨.host trivial (.result h), ⟨eq.live,eq.fresh⟩⟩
    | cancel h => exact ⟨.host trivial (.cancel h), ⟨eq.live,eq.fresh⟩⟩
    | @cqe k l more pending =>
      refine ⟨.host trivial (.cqe pending), ⟨?_,eq.fresh⟩⟩
      cases more with
      | true => exact eq.live
      | false => exact fun i m => eq.live i (List.mem_filter.mp m).1
    | release => cases allowed
  | wait pending => exact ⟨.wait pending,eq⟩
  | waitReceive pending => exact ⟨.waitReceive pending,eq⟩
  | @receive _ _ _ _ _ _ b valid =>
    refine ⟨.receive valid, ⟨?_,eq.fresh⟩⟩
    intro k m
    cases b
    · exact (eq.live k m).2
    · exact (eq.live k m).1
  | commit valid flow =>
    cases valid with
    | @release rs r session owned =>
      cases flow with
      | release clear fresh =>
        refine ⟨.commit (.release owned) (.release ?_ fresh),
          ⟨fun k m => (eq.live k m).2 (by simp [blocks,clear k m]),eq.fresh⟩⟩
        intro k m
        have head := (eq.live k m).1
        simpa [blocks,clear k m] using head.symm
    | send => cases flow; exact ⟨.commit .send rfl,⟨fun k m => (eq.live k m).2 rfl,eq.fresh⟩⟩
    | recv => cases flow; exact ⟨.commit .recv rfl,⟨fun k m => (eq.live k m).2 rfl,eq.fresh⟩⟩
    | close => cases flow; exact ⟨.commit .close rfl,⟨fun k m => (eq.live k m).2 rfl,eq.fresh⟩⟩

private theorem transport_run (eq : Tracks left right s) (run : Run left s events last) :
    Run right s events last := by
  induction run with
  | nil => exact .nil
  | cons step _ ih =>
    obtain ⟨next,h⟩ := transport_step eq step
    exact .cons next (ih h)

/-- The exact same events reach the exact same ledger and source state.
    This includes future admissions, delayed terminals and noncommitting polls. -/
theorem run_iff {left right : Loans} (s : State)
    (live : ∀ k ∈ s.lifetime.live, ∀ r, r ∈ frontier (left k) s.source.program ↔
                                         r ∈ frontier (right k) s.source.program)
    (fresh : ∀ k, k ∉ s.lifetime.issued → left k = right k) :
    Run left s es last ↔ Run right s es last :=
  ⟨transport_run ⟨fun k m => (agrees_iff _).mpr (live k m),fresh⟩,
   transport_run ⟨fun k m => (agrees_iff _).mpr (fun r => (live k m r).symm),
     fun k m => (fresh k m).symm⟩⟩

private theorem filter_eraseDups {α : Type} [BEq α] [LawfulBEq α] (f : α → Bool)
    (xs : List α) : xs.eraseDups.filter f = (xs.filter f).eraseDups := by
  match xs with
  | [] => rfl
  | a :: as =>
    rw [List.eraseDups_cons, List.filter_cons, List.filter_cons,
      filter_eraseDups f (as.filter fun x => !x == a)]
    split
    · simp only [List.eraseDups_cons, List.filter_filter, Bool.and_comm]
    · rename_i h
      have same : (as.filter fun x => !x == a).filter f = as.filter f := by
        rw [List.filter_filter]
        apply List.filter_congr
        intro x _
        by_cases e : x = a <;> simp [e, h]
      rw [same]
termination_by xs.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le ..)

/-- Traverse the true arm first. Only slots new to the false arm extend
    the row. A shared suffix can contribute a given slot at most once. -/
def firstReleases (held : List Resource) : Program → List Resource
  | .pure _ => []
  | .seq (.release r) tail => if r ∈ held then [r] else firstReleases held tail
  | .seq _ tail => firstReleases held tail
  | .receive yes no =>
    let left := firstReleases held yes
    left ++ (firstReleases held no).removeAll left

theorem firstReleases_eq (held : List Resource) (p : Program) :
    firstReleases held p = (frontier held p).eraseDups := by
  induction p with
  | pure => rfl
  | seq a p ih =>
    cases a with
    | release r => by_cases h : r ∈ held <;> simp [firstReleases, frontier, h, ih, List.eraseDups_cons]
    | _ => exact ih
  | receive _ _ yes no =>
    simp only [firstReleases, frontier, yes, no, List.eraseDups_append]
    rw [List.removeAll, List.removeAll, filter_eraseDups]
    simp

/-- Every intermediate row is bounded by the inventory of this request. -/
theorem firstReleases_length_le (held : List Resource) (p : Program) :
    (firstReleases held p).length ≤ held.length := by
  have distinct : (firstReleases held p).Nodup := by
    induction p with
    | pure => exact .nil
    | seq a p ih =>
      cases a with
      | release r => by_cases h : r ∈ held <;> simp [firstReleases, h, ih]
      | _ => exact ih
    | receive y n iy ino =>
      rw [firstReleases]
      refine List.pairwise_append.mpr ⟨iy, ino.filter _, ?_⟩
      intro r hr s hs same
      subst s
      simp [List.removeAll, hr] at hs
  apply distinct.length_le_of_subset
  rw [firstReleases_eq]
  exact fun _ h => subset held p (List.mem_eraseDups.mp h)

/-- Empty first-release sets occupy no row. The caller keeps the live key
    inventory for processing terminal reports, including those empty rows. -/
def rows (loans : Loans) (p : Program) : List Key → List (Key × List Resource)
  | [] => []
  | k::ks =>
    let held := firstReleases (loans k) p
    if held.isEmpty then rows loans p ks else (k,held) :: rows loans p ks

def snapshot (loans : Loans) (s : State) := rows loans s.source.program s.lifetime.live

/-- Read the transferred rows for previously issued identities. A fresh
    request takes its inventory from the admitting host. -/
def install (table : List (Key × List Resource)) (issued : List Key) (fresh : Loans) : Loans := fun k =>
  if k ∈ issued then (table.lookup k).getD [] else fresh k

private theorem lookup_rows (loans : Loans) (p : Program) (ks : List Key) (k : Key) :
    ((rows loans p ks).lookup k).getD [] =
      if k ∈ ks then firstReleases (loans k) p else [] := by
  induction ks with
  | nil => simp [rows]
  | cons j ks ih =>
    cases h : firstReleases (loans j) p with
    | nil => by_cases same : k = j <;> simp_all [rows]
    | cons r rs =>
      by_cases same : k = j
      · subst j
        simp [rows,h]
      · simp [rows,h,List.lookup_cons,same,beq_eq_false_iff_ne.mpr same,ih]

theorem snapshot_execution (loans : Loans) (s : State) (events : List Event) :
    BranchExecution.execute (install (snapshot loans s) s.lifetime.issued loans) s events =
    BranchExecution.execute loans s events := by
  apply Option.eq_of_eq_some
  intro last
  rw [BranchExecution.execute_iff,BranchExecution.execute_iff]
  apply run_iff
  · intro k pending
    by_cases issued : k ∈ s.lifetime.issued
    · simp only [install,issued,snapshot,lookup_rows,pending,↓reduceIte,firstReleases_eq]
      have h := narrow (large:=loans k) (small:=(frontier (loans k) s.source.program).eraseDups)
        s.source.program (fun _ m => List.mem_eraseDups.mpr m)
        (fun _ m => subset _ _ (List.mem_eraseDups.mp m))
      exact fun r => ((agrees_iff _).mp h r).symm
    · simp [install,issued]
  · intro k free
    simp [install,free]

theorem sequence_execution (loans : Loans) (s : Execution.State) (es : List Execution.Event) :
    Execution.execute (install (snapshot loans (BranchExecution.embedState s)) s.lifetime.issued loans) s es =
    Execution.execute loans s es := by
  apply Option.eq_of_eq_some
  intro last
  rw [Execution.execute_iff,Execution.execute_iff,← BranchExecution.run_embed_iff,
      ← BranchExecution.run_embed_iff,← BranchExecution.execute_iff,← BranchExecution.execute_iff]
  exact congrArg (· = some (BranchExecution.embedState last))
    (snapshot_execution loans (BranchExecution.embedState s) (es.map BranchExecution.embedEvent)) |>.to_iff

/-- The test supplies only reply bits. Its poll labels come from the endpoint.
    A requested poll after return has no label and fails the test. -/
def trial : Program → List Bool → Option (List Event)
  | _, [] => some []
  | .pure _, _::_ => none
  | .seq a p, b::bs => (trial p bs).map (.poll a ⟨⟨0,.ok⟩,b⟩ :: ·)
  | .receive yes no, b::bs =>
    (trial (if b then yes else no) bs).map (.poll (.recv .bool) ⟨⟨0,.ok⟩,b⟩ :: ·)

def observe (loans : Loans) (s : State) (events : Option (List Event)) : Bool :=
  (events.bind (BranchExecution.execute loans s)).isSome

private theorem observe_cons (loans : Loans) (s : State) (e : Event) (tail : Option (List Event)) :
    observe loans s (tail.map (e :: ·)) =
      (BranchExecution.advance loans s e).any (fun next => observe loans next tail) := by
  cases tail <;> cases h : BranchExecution.advance loans s e <;>
    simp [observe,BranchExecution.execute,h]

/-- A checked release can use only a currently owned, unretired input. -/
def Available (s : Sequence.State) (l : Lifetime.State) : Prop :=
  ∀ r ∈ s.owned, r ∉ l.retired

private def finish : Action → Lifetime.State → Lifetime.State
  | .release r, l => {l with retired := r::l.retired}
  | _, l => l

private theorem finish_live (a : Action) (l : Lifetime.State) : (finish a l).live = l.live := by
  cases a <;> rfl

private theorem still_available (v : a.Valid s mid) (wf : s.WF) (ok : Available s l) :
    Available mid (finish a l) := by
  cases v with
  | @release rs r _ owned =>
    intro x m
    simp only [finish,List.mem_cons,not_or]
    exact ⟨((List.Nodup.mem_erase_iff wf).mp m).1,ok x (List.mem_of_mem_erase m)⟩
  | send => exact ok
  | recv => exact ok
  | close => exact ok

/-- A cut reached from checked entry has the availability premise of the
    distinguishing experiment, even after successful earlier releases. -/
theorem reachable_available (run : Run loans start es last) (wf : start.source.state.WF)
    (available : Available start.source.state start.lifetime) :
    last.source.state.WF ∧ Available last.source.state last.lifetime := by
  induction run with
  | nil => exact ⟨wf,available⟩
  | cons step _ ih =>
    apply ih
    · cases step with
      | commit valid _ => exact valid.preserves_wf wf
      | receive valid => exact valid.preserves_wf wf
      | _ => exact wf
    · cases step with
      | host allowed change =>
        cases change with
        | release => cases allowed
        | _ => exact available
      | wait _ | waitReceive _ => exact available
      | receive valid => cases valid; exact available
      | commit valid flow =>
        cases valid with
        | release own => cases flow; exact still_available (.release own) wf available
        | send | recv | close => cases flow; exact available

private theorem retire_solo (v : a.Valid s mid) (ok : Available s l)
    (only : ∀ j, j ∈ l.live ↔ j = k) :
    Execution.retire loans a l =
      if blocks (loans k) a then none else some (finish a l) := by
  cases v with
  | @release rs r _ owned =>
    have clear : Lifetime.Clear loans l r ↔ r ∉ loans k := by
      refine ⟨fun h => h k ((only _).mpr rfl),fun h j m => ?_⟩
      simpa [(only j).mp m] using h
    by_cases h : r ∈ loans k <;> simp [Execution.retire,Lifetime.advance,blocks,finish,clear,h,ok r owned]
  | _ => rfl

/-- With just this request still live, a test of the first-release set is an
    actual observation of the coupled machine. Other ledger history is allowed. -/
theorem physical_trial (typed : Branch.Typed p s out) (wf : s.WF) (ok : Available s l)
    (only : ∀ j, j ∈ l.live ↔ j = k) (loans : Loans) (bs : List Bool) :
    observe loans ⟨⟨p,s⟩,l⟩ (trial p bs) = permits (loans k) p bs := by
  induction typed generalizing l bs with
  | pure => cases bs <;> rfl
  | @seq a s mid p _ v _ ih =>
    cases bs with
    | nil => rfl
    | cons b bs =>
      simp only [trial,observe_cons,BranchExecution.advance,↓reduceIte,
        Sequence.Action.advance_iff.mpr v,retire_solo v ok only,permits]
      cases h : blocks (loans k) a with
      | true => simp
      | false =>
        simpa using ih (v.preserves_wf wf) (still_available v wf ok)
          (by simpa only [finish_live] using only) bs
  | @receive _ _ yes no _ v _ _ iy ino =>
    cases bs with
    | nil => rfl
    | cons b bs =>
      cases v
      cases b <;> simp only [trial,observe_cons,BranchExecution.advance,
        Sequence.Action.advance,↓reduceIte,Option.map_some,Option.any_some,permits]
      · exact ino wf ok only bs
      · exact iy wf ok only bs

private def terminals (keys : List Key) : List Event := keys.map (fun k => .host (.cqe k false))

private def afterTerminals (l : Lifetime.State) : List Key → Lifetime.State
  | [] => l
  | k::ks => afterTerminals (l.complete k false) ks

private theorem survivors (l : Lifetime.State) (ks : List Key) (i : Key) :
    i ∈ (afterTerminals l ks).live ↔ i ∈ l.live ∧ i ∉ ks := by
  induction ks generalizing l with
  | nil => simp [afterTerminals]
  | cons k ks ih => simp [afterTerminals,ih,Lifetime.State.complete,and_assoc]

private theorem same_retired (l : Lifetime.State) (ks : List Key) :
    (afterTerminals l ks).retired = l.retired := by
  induction ks generalizing l with
  | nil => rfl
  | cons k ks ih => exact ih (l.complete k false)

private theorem terminate (loans : Loans) (l : Lifetime.State) (c : Branch.Config)
    (distinct : keys.Nodup) (valid : keys ⊆ l.live) :
    BranchExecution.execute loans ⟨c,l⟩ (terminals keys) = some ⟨c,afterTerminals l keys⟩ := by
  induction keys generalizing l with
  | nil => rfl
  | cons k ks ih =>
    have h := List.nodup_cons.mp distinct
    have tail : ks ⊆ (l.complete k false).live := by
      intro j member
      apply List.mem_filter.mpr
      exact ⟨valid (List.mem_cons_of_mem _ member), by simpa using
        (show j ≠ k from fun same => h.1 (same ▸ member))⟩
    simpa [terminals,BranchExecution.execute,BranchExecution.advance,Execution.HostAllowed,
      Lifetime.advance,valid List.mem_cons_self,afterTerminals] using ih (l.complete k false) h.2 tail

private theorem execute_append (loans : Loans) (s : State) (first rest : List Event) :
    BranchExecution.execute loans s (first ++ rest) =
    (BranchExecution.execute loans s first).bind (fun mid => BranchExecution.execute loans mid rest) := by
  induction first generalizing s with
  | nil => rfl
  | cons e es ih => simp [BranchExecution.execute,Option.bind_assoc,ih]

/-- Exact information at a cut with independently deliverable terminal reports.
    Two inventories with the same fresh admissions permit exactly the same
    finite event traces iff every live key has the same set of first releases. -/
theorem exact (left right : Loans) (typed : Branch.Typed p s out) (wf : s.WF)
    (ok : Available s l) (distinct : l.live.Nodup)
    (fresh : ∀ k, k ∉ l.issued → left k = right k) :
    (∀ events, (BranchExecution.execute left ⟨⟨p,s⟩,l⟩ events).isSome =
               (BranchExecution.execute right ⟨⟨p,s⟩,l⟩ events).isSome) ↔
      ∀ k ∈ l.live, ∀ r, r ∈ frontier (left k) p ↔ r ∈ frontier (right k) p := by
  constructor
  · intro seen k pending
    apply (same_tests_iff p _ _).mp
    let others := l.live.filter (· != k)
    have dis : others.Nodup := distinct.filter _
    have sub : others ⊆ l.live := fun _ m => (List.mem_filter.mp m).1
    have solo (j) : j ∈ (afterTerminals l others).live ↔ j = k := by
      rw [survivors]
      simp only [others,List.mem_filter,bne_iff_ne]
      grind
    have remain : Available s (afterTerminals l others) := by simpa only [Available,same_retired] using ok
    intro bs
    rw [← physical_trial typed wf remain solo left,← physical_trial typed wf remain solo right]
    cases found : trial p bs with
    | none => rfl
    | some es =>
      have test := seen (terminals others ++ es)
      simpa only [observe,execute_append,terminate _ _ _ dis sub,Option.bind] using test
  · intro live es
    have same : BranchExecution.execute left ⟨⟨p,s⟩,l⟩ es =
                BranchExecution.execute right ⟨⟨p,s⟩,l⟩ es := by
      apply Option.eq_of_eq_some
      intro last
      rw [BranchExecution.execute_iff,BranchExecution.execute_iff]
      exact run_iff _ live fresh
    rw [same]

/-- Every inventory indistinguishable by future runs must retain every
    member of a live key's first-release set. The snapshot attains this bound. -/
theorem least (left right : Loans) (typed : Branch.Typed p s out) (wf : s.WF)
    (ok : Available s l) (distinct : l.live.Nodup)
    (fresh : ∀ k, k ∉ l.issued → left k = right k)
    (seen : ∀ es, (BranchExecution.execute left ⟨⟨p,s⟩,l⟩ es).isSome =
                  (BranchExecution.execute right ⟨⟨p,s⟩,l⟩ es).isSome) :
    ∀ k ∈ l.live, frontier (left k) p ⊆ right k := by
  intro k live r held
  exact subset _ _ (((exact left right typed wf ok distinct fresh).mp seen k live r).mp held)

/-- A successor can consume a checked table at a different code address.
    Its accepted suffix still has the original physical ledger derivation. -/
theorem relocate (old : Branch.Represents a pc p) (new : Branch.Represents b dest p)
    (tableOk : snapshot loans ⟨⟨p,s⟩,ledger⟩ = table)
    (accepted : BranchExecution.execute (install table ledger.issued loans) ⟨⟨p,s⟩,ledger⟩ es = some last) :
    ∃ i j,
      Branch.MachineRun a ⟨pc,s⟩ (es.flatMap Event.replies) ⟨i,last.source.state⟩ ∧
      Branch.MachineRun b ⟨dest,s⟩ (es.flatMap Event.replies) ⟨j,last.source.state⟩ ∧
      Branch.Represents a i last.source.program ∧ Branch.Represents b j last.source.program ∧
      Lifetime.Run loans ledger (es.flatMap Event.lifetimes) last.lifetime := by
  subst table
  rw [snapshot_execution loans ⟨⟨p,s⟩,ledger⟩] at accepted
  exact EndpointReplacement.coupled old new (BranchExecution.execute_iff.mp accepted)

end Koto.LoanFrontier
