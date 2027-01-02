import Proof.PeerTests

/-! One fixed outstanding request can distinguish local release orders.
    The observable part of a release is a successful poll, without the
    resource name. No test reads an offer or assumes an eventual response. -/
namespace Koto.Branch.OwnerTest

open Sequence (Resource Value Action State)
open HandlerCut (Frontier frontier)
open EndpointBehavior (Fresh normal next typed_offer)
open Theory (Law ack)

/-- A release hides the name of the resource. Communication retains its data. -/
def label : Action → Option Action
  | .release _ => none
  | a => some a

inductive Trial where
  | stop
  | returned (v : Value)
  | poll (action : Option Action) (reply : Bool) (tail : Trial)
  deriving DecidableEq, Repr

def Trial.polls : Trial → Nat
  | .poll _ _ t => t.polls + 1
  | _ => 0

structure Experiment where
  hold : Option Resource
  trial : Trial
  deriving DecidableEq, Repr

/-- Only two distinct releases need a loan. Hold the resource the
    second program would release, so the first can still commit. -/
private def borrow : Action → Frontier → Option Resource
  | .release _, .offered (.release r) => some r
  | _, _ => none

private def build (p q : Program) (bs : List Bool) : Experiment :=
  match frontier p, bs with
  | .returned v, _ => ⟨none,.returned v⟩
  | .offered a, [] => ⟨borrow a (frontier q),.poll (label a) false .stop⟩
  | .offered a, b :: rest =>
    let e := build (next p b) (next q b) rest
    ⟨e.hold,.poll (label a) b e.trial⟩

/-- Choose the initial loan and the entire observable trial before
    running either endpoint. -/
def distinguish (p q : Program) : Option Experiment :=
  if normal p = normal q then none else some (build p q (Theory.test p.depth p q))

theorem distinguish_none : distinguish p q = none ↔ Law p q := by
  simp [distinguish,Theory.complete]

def eligible (s : State) (hold : Option Resource) := ∀ r, hold = some r → r ∈ s.owned

def available (hold : Option Resource) (a : Action) :=
  ∀ r, a = .release r → hold ≠ some r

private theorem lift_hold (v : a.Valid s t) (wf : s.WF) (h : eligible t hold) :
    eligible s hold ∧ available hold a := by
  constructor
  · intro r eq
    have kept := h r eq
    cases v with
    | release => exact List.erase_subset kept
    | _ => exact kept
  · rintro r rfl eq
    exact v.release_consumed wf (h r eq)

/-- The symbolic test uses no loan ledger. -/
inductive Pass (hold : Option Resource) : Program → Trial → Prop where
  | stop : Pass hold p .stop
  | returned : frontier p = .returned v → Pass hold p (.returned v)
  | poll : frontier p = .offered a → available hold a → Pass hold (next p b) t →
      Pass hold p (.poll (label a) b t)

def covers (s : State) (p q : Program) :=
  ∀ h, eligible s h → ∀ t, Pass h p t → Pass h q t

private theorem invert (h : Pass hold q (.poll x b t)) :
    ∃ c, frontier q = .offered c ∧ label c = x ∧ available hold c ∧ Pass hold (next q b) t := by
  cases h
  exact ⟨_,by assumption,rfl,by assumption,by assumption⟩

private def Separates (s : State) (p q : Program) (e : Experiment) :=
  eligible s e.hold ∧ Pass e.hold p e.trial ∧ ¬ Pass e.hold q e.trial ∧
    e.trial.polls ≤ p.depth

private theorem at_offer (hp : frontier p = .offered a) (hq : frontier q = .offered c)
    (tq : Typed q s out) (ne : a ≠ c) :
    Separates s p q ⟨borrow a (.offered c),.poll (label a) false .stop⟩ := by
  have ok : available (borrow a (.offered c)) a := by
    rintro r rfl
    cases c <;> simp_all [borrow]
    exact Ne.symm ne
  refine ⟨?_,.poll hp ok .stop,?_,?_⟩
  · obtain ⟨_,valid,_⟩ := typed_offer tq hq
    cases valid <;> cases a <;> simp_all [eligible,borrow]
  · intro pass
    obtain ⟨_,h,same,can,_⟩ := invert pass
    rw [hq] at h
    cases h
    cases a <;> cases c <;> simp_all [available,label,borrow]
  · cases p <;> cases hp <;> simp [Trial.polls,Program.depth]

private theorem build_separates (d : Theory.Difference p q bs)
    (tp : Typed p s out) (tq : Typed q s out) (wf : s.WF) :
    Separates s p q (build p q bs) := by
  induction d generalizing s with
  | @here p q diff =>
    rw [build.eq_def]
    cases hp : frontier p with
    | returned v =>
      refine ⟨by simp [eligible],.returned hp,?_,Nat.zero_le _⟩
      intro pass
      cases pass with | returned h => exact diff (hp.trans h.symm)
    | offered a =>
      cases hq : frontier q with
      | returned =>
        refine ⟨by simp [eligible,borrow],.poll hp (by simp [available,borrow]) .stop,?_,?_⟩
        · intro pass
          obtain ⟨_,h,_⟩ := invert pass
          rw [hq] at h
          cases h
        · cases p <;> cases hp <;> simp [Trial.polls,Program.depth]
      | offered c =>
        exact at_offer hp hq tq (fun eq => diff (by rw [hp,hq,eq]))
  | @step p a q b bs hp hq _ ih =>
    obtain ⟨_,valid,tail⟩ := typed_offer tp hp
    obtain ⟨_,checked,rest⟩ := typed_offer tq hq
    have eq := (Action.advance_iff.mpr valid).symm.trans (Action.advance_iff.mpr checked)
    cases eq
    obtain ⟨ok,pass,refused,bound⟩ := ih (tail b) (rest b) (valid.preserves_wf wf)
    obtain ⟨before,can⟩ := lift_hold valid wf ok
    rw [build.eq_def,hp]
    refine ⟨before,.poll hp can pass,?_,?_⟩
    · intro other
      obtain ⟨_,_,_,_,suffix⟩ := invert other
      exact refused suffix
    · apply Nat.le_trans (Nat.succ_le_succ bound)
      cases p <;> cases hp
      · exact Nat.le_refl _
      · simp only [next,Program.depth]; split <;> omega

theorem complete (tp : Typed p s out) (tq : Typed q s out) (wf : s.WF)
    (h : covers s p q) : Law p q := by
  by_cases eq : normal p = normal q
  · exact Theory.complete.mpr eq
  obtain ⟨ok,pass,refused,_⟩ :=
    build_separates (Theory.first_difference eq (Nat.le_refl _)) tp tq wf
  exact False.elim (refused (h _ ok _ pass))

private theorem transfer (eq : normal p = normal q) (pass : Pass h p t) : Pass h q t := by
  induction pass generalizing q with
  | stop => exact .stop
  | returned hp => exact .returned ((EndpointBehavior.same_frontier eq).symm.trans hp)
  | poll hp ok _ ih =>
    exact .poll ((EndpointBehavior.same_frontier eq).symm.trans hp) ok
      (ih (EndpointBehavior.same_next eq _))

def key : Lifetime.Key := ⟨0,0⟩

def loans (hold : Option Resource) : Lifetime.Loans := fun _ => hold.toList

def active : Lifetime.State := { issued := [key], live := [key] }

theorem admitted (e : eligible s hold) (p : Program) :
    BranchExecution.Step (loans hold) ⟨⟨p,s⟩,{}⟩ (.host (.admit key)) ⟨⟨p,s⟩,active⟩ :=
  .host (by simpa [eligible,Execution.HostAllowed,loans,Option.mem_toList] using e)
    (.admit (by simp) (by simp))

/-- Only the requested success reports and an optional return are visible.
    The trial may stop while the owner is still holding the request. -/
inductive Replay (hold : Option Resource) : BranchExecution.State → Trial → Prop where
  | stop : Replay hold c .stop
  | returned : Replay hold ⟨⟨.pure v,s⟩,l⟩ (.returned v)
  | poll : BranchExecution.Step (loans hold) c (.poll a (ack b)) d →
      Replay hold d t → Replay hold c (.poll (label a) b t)

inductive Reports : List BranchExecution.Event → Program → Trial → Prop where
  | stop : Reports [] p .stop
  | returned : Reports [] (.pure v) (.returned v)
  | poll : Reports es p t → Reports (.poll a (ack b) :: es) p (.poll (label a) b t)

theorem replay_iff :
    Replay hold c t ↔ ∃ es final, BranchExecution.Run (loans hold) c es final ∧
      Reports es final.source.program t := by
  constructor
  · intro play
    induction play with
    | stop => exact ⟨_,_,.nil,.stop⟩
    | returned => exact ⟨_,_,.nil,.returned⟩
    | poll h _ ih =>
      obtain ⟨_,_,run,seen⟩ := ih
      exact ⟨_,_,.cons h run,.poll seen⟩
  · rintro ⟨es,⟨⟨p,s⟩,l⟩,run,seen⟩
    change Reports es p t at seen
    induction seen generalizing c with
    | stop => exact .stop
    | returned => cases run; exact .returned
    | poll _ ih =>
      cases run with
      | cons h tail => exact .poll h (ih tail)

private theorem clear (l : Lifetime.State) (live : l.live = [key]) (r : Resource) :
    Lifetime.Clear (loans hold) l r ↔ hold ≠ some r := by
  simp [Lifetime.Clear,live,loans,Option.mem_toList]

private theorem flow (v : Action.Valid a s t) (wf : s.WF)
    (live : Lifetime.State.live l = [key]) (fresh : Fresh s l) (ok : available hold a) :
    ∃ f, Execution.Flow (loans hold) a l f ∧ f.live = [key] ∧ Fresh t f := by
  cases v with
  | release mem =>
    refine ⟨_, Lifetime.Step.release ((clear l live _).mpr (ok _ rfl)) (fresh _ mem),live,?_⟩
    intro r owns retired
    rcases List.mem_cons.mp retired with same | old
    · subst r; exact (Action.Valid.release_consumed (.release mem) wf) owns
    · exact fresh _ (List.erase_subset owns) old
  | send | recv | close => exact ⟨l,rfl,live,fresh⟩

private theorem realize (pass : Pass hold p t) (typed : Typed p s out) (wf : s.WF)
    (live : Lifetime.State.live l = [key]) (fresh : Fresh s l) :
    Replay hold ⟨⟨p,s⟩,l⟩ t := by
  induction pass generalizing s l with
  | stop => exact .stop
  | @returned p v h => cases p <;> cases h; exact .returned
  | poll h ok _ ih =>
    obtain ⟨_,v,tail⟩ := typed_offer typed h
    obtain ⟨_,f,k,left⟩ := flow v wf live fresh ok
    exact .poll (EndpointBehavior.commit h v f) (ih (tail _) (v.preserves_wf wf) k left)

private theorem reflect (run : Replay hold c t) (live : c.lifetime.live = [key]) :
    Pass hold c.source.program t := by
  induction run with
  | stop => exact .stop
  | returned => exact .returned rfl
  | @poll c a b d t h _ ih =>
    unfold ack at h
    cases h with
    | commit valid f =>
      cases valid with
      | release =>
        change Lifetime.Step _ _ _ _ at f
        cases f with
        | release allowed _ =>
          exact .poll rfl (by
            rintro r eq; cases eq
            exact (clear _ live _).mp allowed) (ih live)
      | send | recv | close =>
        change _ = _ at f
        subst_vars
        exact .poll rfl (by simp [available]) (ih live)
    | receive => exact .poll rfl (by simp [available]) (ih live)
    | wait h | waitReceive h => exact (h rfl).elim

/-- The owner can admit the selected loan before the first poll. Only
    the first endpoint can realize the reported sequence of successes. -/
theorem distinguish_sound (tp : Typed p s out) (tq : Typed q s out) (wf : s.WF)
    (found : distinguish p q = some e) :
    eligible s e.hold ∧ e.trial.polls ≤ p.depth ∧
    Replay e.hold ⟨⟨p,s⟩,active⟩ e.trial ∧ ¬ Replay e.hold ⟨⟨q,s⟩,active⟩ e.trial := by
  unfold distinguish at found
  split at found
  · contradiction
  next different =>
    cases found
    obtain ⟨ok,pass,refused,bound⟩ :=
      build_separates (Theory.first_difference different (Nat.le_refl _)) tp tq wf
    exact ⟨ok,bound,realize pass tp wf rfl (by simp [Fresh,active]),
      fun replay => refused (reflect replay rfl)⟩

theorem owner_iff (tp : Typed p s out) (tq : Typed q s out) (wf : s.WF) :
    Law p q ↔ ∀ h, eligible s h → ∀ t,
      Replay h ⟨⟨p,s⟩,active⟩ t → Replay h ⟨⟨q,s⟩,active⟩ t := by
  have fresh : Fresh s active := by simp [Fresh,active]
  constructor
  · intro eq _ _ _ play
    exact realize (transfer (Theory.complete.mp eq) (reflect play rfl)) tq wf rfl fresh
  · intro h
    apply complete tp tq wf
    intro r e t pass
    exact reflect (h _ e t (realize pass tp wf rfl fresh)) rfl

private theorem swap (a b : Resource) (p : Program)
    (pass : Pass none (Pair.releaseBoth a b p) t) : Pass none (Pair.releaseBoth b a p) t := by
  cases pass with
  | stop => exact .stop
  | returned h => cases h
  | poll h _ tail =>
    cases h
    refine Pass.poll (a := .release b) rfl (by simp [available]) ?_
    cases tail with
    | stop => exact .stop
    | returned h => cases h
    | poll h _ rest =>
      cases h
      exact .poll (a := .release a) rfl (by simp [available]) rest

/-- Zero borrowed resources are insufficient, even with both release
    successes visible. The first commit is possible in only one order
    when the request keeps a loan on the second resource. -/
theorem sharp (a b : Resource) (ne : a ≠ b) (body : Typed p ⟨[],session⟩ out) :
    let s : State := ⟨[a,b],session⟩
    let left := Pair.releaseBoth a b p
    let right := Pair.releaseBoth b a p
    let test := Trial.poll none false .stop
    (∀ t, Replay none ⟨⟨left,s⟩,active⟩ t ↔ Replay none ⟨⟨right,s⟩,active⟩ t) ∧
    eligible s (some b) ∧ Replay (some b) ⟨⟨left,s⟩,active⟩ test ∧
    ¬ Replay (some b) ⟨⟨right,s⟩,active⟩ test := by
  intro s left right test
  obtain ⟨hl,hr,_⟩ := Pair.private_order a b ne body
  obtain ⟨wf,tl⟩ := check_iff.mp hl
  have tr := (check_iff.mp hr).2
  have fresh : Fresh s active := by simp [Fresh,active]
  refine ⟨fun _ => ⟨fun h => ?_, fun h => ?_⟩,by simp [eligible,s],?_,?_⟩
  · exact realize (swap a b p (reflect h rfl)) tr wf rfl fresh
  · exact realize (swap b a p (reflect h rfl)) tl wf rfl fresh
  · exact realize (.poll (a := .release a) rfl (by simp [available,Ne.symm ne]) .stop)
      tl wf rfl fresh
  · intro h
    obtain ⟨c,hc,_,ok,_⟩ := invert (reflect h rfl)
    cases hc
    exact ok _ rfl rfl

end Koto.Branch.OwnerTest
