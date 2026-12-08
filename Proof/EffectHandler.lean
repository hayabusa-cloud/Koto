import Proof.EndpointBehavior

/-! One-shot handlers over well-founded operation trees. Each operation has
    its own answer type. Clauses can perform further operations before or
    after spending a saved continuation. -/
namespace Koto.EffectHandler
open Sequence (Action State Value Result)

inductive Tree (Op : Type) (Answer : Op → Type) (X : Type) where
  | ret (x : X)
  | act (a : Action) (rest : Tree Op Answer X)
  | recv (rest : Bool → Tree Op Answer X)
  | ask (op : Op) (rest : Answer op → Tree Op Answer X)

variable {Op : Type} {Answer : Op → Type}
local notation "T" => Tree Op Answer

def Tree.bind (t : T X) (k : X → T Y) : T Y :=
  match t with
  | .ret x => k x
  | .act a p => .act a (p.bind k)
  | .recv p => .recv fun b => (p b).bind k
  | .ask o p => .ask o fun v => (p v).bind k

abbrev Post (X : Type) := X → State → Prop
abbrev Spec (X : Type) := Post X → State → Prop

private def next (a : Action) (s : State) (P : State → Prop) :=
  match a.advance s with
  | none => False
  | some u => P u

private theorem next_valid : next a s P ↔ ∃ u, a.Valid s u ∧ P u := by
  cases eq : a.advance s <;> simp [next,eq,← Sequence.Action.advance_iff]

private theorem next_and (a : Action) (s : State) (P Q : State → Prop) :
    next a s (fun u => P u ∧ Q u) ↔ next a s P ∧ next a s Q := by
  cases eq : a.advance s <;> simp [next,eq]

private theorem next_factors (h : ∀ u, R u ↔ P u ∧ Q u) :
    next a s R ↔ next a s P ∧ next a s Q := by
  rw [show R = fun u => P u ∧ Q u from funext (fun u => propext (h u))]
  exact next_and ..

def Tree.pre (t : T X) (P : Post X) (s : State) : Prop :=
  match t with
  | .ret x => P x s
  | .act a p => next a s (p.pre P)
  | .recv p => next (.recv .bool) s fun u => ∀ b, (p b).pre P u
  | .ask _ p => ∀ a, (p a).pre P s

/-- Infer an identity endpoint transition from the residual tree. Each
    admitted host action in this fragment consumes a session constructor or
    a resource. An operation with no possible answer cannot reveal the
    source frames behind it by answer substitution. -/
def Tree.identityPath : T X → Prop
  | .ret _ => True
  | .act _ _ | .recv _ => False
  | .ask op k => Nonempty (Answer op) ∧ ∀ a, (k a).identityPath

theorem identity_preserves (t : T X) (idPath : t.identityPath) (s : State) :
    t.pre (fun _ last => last = s) s := by
  induction t with
  | ret => rfl
  | act | recv => exact False.elim idPath
  | ask _ _ ih => exact fun a => ih a (idPath.2 a)

/-- Every open operation in the tree has a possible answer. -/
def Tree.answerable : T X → Prop
  | .ret _ => True
  | .act _ p => p.answerable
  | .recv k => ∀ b, (k b).answerable
  | .ask o k => Nonempty (Answer o) ∧ ∀ a, (k a).answerable

private noncomputable def rank (s : State) := s.owned.length + sizeOf s.session

private theorem consumes (step : Action.Valid a s u) : rank u < rank s := by
  cases step with
  | release member =>
    simp only [rank,List.length_erase_of_mem member]
    have := List.length_pos_of_mem member
    omega
  | send | recv | close => simp [rank] <;> omega

private theorem has_return (t : T X) (possible : t.answerable) (ok : t.pre P s) :
    ∃ x u, P x u ∧ rank u ≤ rank s := by
  induction t generalizing s with
  | ret x => exact ⟨x,s,ok,Nat.le_refl _⟩
  | act a p ih =>
    obtain ⟨u,step,rest⟩ := next_valid.mp ok
    obtain ⟨x,v,h,le⟩ := ih possible rest
    exact ⟨x,v,h,Nat.le_trans le (Nat.le_of_lt (consumes step))⟩
  | recv k ih =>
    obtain ⟨u,step,rest⟩ := next_valid.mp ok
    obtain ⟨x,v,h,le⟩ := ih true (possible true) (rest true)
    exact ⟨x,v,h,Nat.le_trans le (Nat.le_of_lt (consumes step))⟩
  | ask o k ih =>
    obtain ⟨a⟩ := possible.1
    exact ih a (possible.2 a) (ok a)

/-- When every open operation can answer, an unchanged returned state
    characterizes an identity path. Each physical action strictly decreases
    the remaining obligations along even one returned execution. -/
theorem identity_iff (t : T X) (possible : t.answerable) (s : State) :
    t.identityPath ↔ t.pre (fun _ last => last = s) s := by
  refine ⟨fun idPath => identity_preserves t idPath s,?_⟩
  induction t with
  | ret => exact fun _ => True.intro
  | act a p =>
    intro ok
    obtain ⟨u,step,rest⟩ := next_valid.mp ok
    obtain ⟨_,last,eq,le⟩ := has_return p possible rest
    exact (Nat.not_le_of_lt (consumes step)) (eq ▸ le)
  | recv k =>
    intro ok
    obtain ⟨u,step,rest⟩ := next_valid.mp ok
    obtain ⟨_,last,eq,le⟩ := has_return (k true) (possible true) (rest true)
    exact (Nat.not_le_of_lt (consumes step)) (eq ▸ le)
  | ask o k ih => exact fun ok => ⟨possible.1,fun a => ih a (possible.2 a) (ok a)⟩

/-- A close before an unanswerable operation satisfies every condition on
    returned states. Its first physical action still precludes an identity. -/
theorem close_before_empty (o : Op) (absurdAnswer : Answer o → False) :
    let tail : T Value := .ask o fun a => (absurdAnswer a).elim
    let p := Tree.act .close tail
    (∀ P, p.pre P ⟨[],some .end⟩) ∧ ¬p.identityPath :=
  ⟨fun _ a => (absurdAnswer a).elim,fun impossible => impossible⟩

private def both (P Q : Post X) : Post X := fun x s => P x s ∧ Q x s

theorem pre_bind (t : T X) (k : X → T Y) (P : Post Y) :
    (t.bind k).pre P = t.pre (fun x => (k x).pre P) := by
  induction t with
  | ret => rfl
  | act _ _ ih => funext s; simp [Tree.bind,Tree.pre,ih]
  | recv _ ih | ask _ _ ih => funext s; simp [Tree.bind,Tree.pre,ih]

theorem pre_and (t : T X) (P Q : Post X) (s : State) :
    t.pre (fun x u => P x u ∧ Q x u) s ↔ t.pre P s ∧ t.pre Q s := by
  induction t generalizing s with
  | ret => rfl
  | act _ _ ih => exact next_factors ih
  | recv _ ih => simp only [Tree.pre,ih,forall_and]; exact next_and ..
  | ask _ _ ih => simp only [Tree.pre,ih,forall_and]

theorem pre_mono (t : T X) (h : ∀ x s, P x s → Q x s) : t.pre P s → t.pre Q s := by
  have eq : (fun x s => P x s ∧ Q x s) = P := by
    funext x u; exact propext ⟨And.left, fun hp => ⟨hp,h x u hp⟩⟩
  have spec := pre_and t P Q s
  rw [eq] at spec
  exact fun ok => (spec.mp ok).2

/-- A deep resumption returns the handler's output Y. A shallow one
    returns the original computation's result X. -/
inductive Mode (X Y : Type) : Type → Type 1 where
  | deep : Mode X Y Y
  | shallow : Mode X Y X

def Mode.select {F : Type → Type} (m : Mode X Y Z) (raw : A → F X) (under : A → F Y) :
    A → F Z := match m with
  | .deep => under
  | .shallow => raw

inductive Use (Op : Type) (Answer : Op → Type) (A Z Y : Type) where
  | stop (v : Y)
  | resume (answer : A) (after : Z → Tree Op Answer Y)

structure Handler (Op : Type) (Answer : Op → Type) (X Y Z : Type) where
  onReturn : X → Tree Op Answer Y
  clause : (op : Op) → Option (Tree Op Answer (Use Op Answer (Answer op) Z Y))

structure Meaning (Op : Type) (Answer : Op → Type) (X : Type) where
  code : Tree Op Answer X
  accepts : Spec X

private def raw (p : T X) : Meaning Op Answer X := ⟨p,p.pre⟩

private def hostAction (a : Action) (v : Meaning Op Answer X) : Meaning Op Answer X :=
  ⟨.act a v.code, fun P s => next a s (v.accepts P)⟩

private def hostReceive (k : Bool → Meaning Op Answer X) : Meaning Op Answer X :=
  ⟨.recv (fun b => (k b).code), fun P s => next (.recv .bool) s (fun u => ∀ b, (k b).accepts P u)⟩

private def forward (op : Op) (k : Answer op → Meaning Op Answer X) : Meaning Op Answer X :=
  ⟨.ask op (fun a => (k a).code), fun P s => ∀ a, (k a).accepts P s⟩

private def openUse (k : A → Meaning Op Answer Z) : Use Op Answer A Z Y → T Y
  | .stop v => .ret v
  | .resume a after => (k a).code.bind after

/-- Dropping the saved work requires evidence at the capture site, including
    obligations that a nested discarded continuation erased from its code. -/
def CanDrop (k : A → Meaning Op Answer Z) (s : State) :=
  Nonempty A ∧ ∀ a, (k a).code.identityPath ∧ (k a).accepts (fun _ _ => True) s

private def clauseMeaning (c : T (Use Op Answer A Z Y)) (k : A → Meaning Op Answer Z) :
    Meaning Op Answer Y where
  code := c.bind (openUse k)
  accepts P captured := c.pre (fun use now => match use with
    | .stop v => CanDrop k captured ∧ P v now
    | .resume a after => now = captured ∧ (k a).accepts (fun z => (after z).pre P) now) captured

/-- Uncovered operations retain their delimiter. The clause itself runs
    outside the selected delimiter, including its code after resumption. -/
def handle (m : Mode X Y Z) (h : Handler Op Answer X Y Z) (t : T X) : Meaning Op Answer Y :=
  match t with
  | .ret v => raw (h.onReturn v)
  | .act a p => hostAction a (handle m h p)
  | .recv p => hostReceive fun b => handle m h (p b)
  | .ask op p =>
    let tails := fun a => handle m h (p a)
    match h.clause op with
    | none => forward op tails
    | some c => clauseMeaning c (m.select (fun a => raw (p a)) tails)

/-- The runner reaches a value or the first matching operation. A capture
    retains the original tail for every possible operation answer. -/
inductive Frontier (Op : Type) (Answer : Op → Type) (X Y Z : Type) where
  | returned (x : X)
  | caught (op : Op) (clause : Tree Op Answer (Use Op Answer (Answer op) Z Y))
      (resume : Answer op → Tree Op Answer X)

def first (h : Handler Op Answer X Y Z) : T X → T (Frontier Op Answer X Y Z)
  | .ret v => .ret (.returned v)
  | .act a p => .act a (first h p)
  | .recv k => .recv fun b => first h (k b)
  | .ask op k => match h.clause op with
    | none => .ask op fun a => first h (k a)
    | some c => .ret (.caught op c k)

private def continueWith (t : T U) (k : U → Meaning Op Answer Y) : Meaning Op Answer Y :=
  match t with
  | .ret v => k v
  | .act a p => hostAction a (continueWith p k)
  | .recv p => hostReceive fun b => continueWith (p b) k
  | .ask op p => forward op fun a => continueWith (p a) k

/-- One shallow dispatch. Only invocation of the saved tail may reenter the
    delimiter. Return clauses, operation clauses and post-resume code run
    in their enclosing context. -/
def dispatch (m : Mode X Y Z) (h : Handler Op Answer X Y Z)
    (reenter : T X → Meaning Op Answer Y) (p : T X) : Meaning Op Answer Y :=
  continueWith (first h p) fun
    | .returned x => raw (h.onReturn x)
    | .caught _ c k => clauseMeaning c (m.select (fun a => raw (k a)) (fun a => reenter (k a)))

theorem dispatch_handle (m : Mode X Y Z) (h : Handler Op Answer X Y Z) (p : T X) :
    dispatch m h (handle m h) p = handle m h p := by
  induction p with
  | ret => rfl
  | act a p ih => exact congrArg (hostAction a) ih
  | recv k ih => exact congrArg hostReceive (funext ih)
  | ask op k ih =>
    cases eq : h.clause op with
    | none => simpa only [dispatch,first,eq,continueWith,handle] using
        congrArg (forward op) (funext ih)
    | some c => simp only [dispatch,first,eq,continueWith,handle]

/-- The frontier equation determines both the entire residual tree and its
    one-shot obligations, including frontiers before an answer is available. -/
theorem dispatch_unique (m : Mode X Y Z) (h : Handler Op Answer X Y Z)
    (f : T X → Meaning Op Answer Y) (law : ∀ p, f p = dispatch m h f p) :
    f = handle m h := by
  funext p
  induction p with
  | ret => rw [law]; rfl
  | act a p ih =>
    rw [law]
    exact congrArg (hostAction a) ((law p).symm.trans ih)
  | recv k ih =>
    rw [law]
    exact congrArg hostReceive (funext fun b => (law (k b)).symm.trans (ih b))
  | ask op k ih =>
    rw [law]
    cases eq : h.clause op with
    | none => simpa only [dispatch,first,eq,continueWith,handle] using
        congrArg (forward op) (funext fun a => (law (k a)).symm.trans (ih a))
    | some c => simp only [dispatch,first,eq,continueWith,handle,ih]

theorem stop_deep_iff (h : Handler Op Answer X Y Y) (k : Answer op → T X)
    (hit : h.clause op = some (.ret (.stop v))) (P : Post Y) (s : State) :
    (handle .deep h (.ask op k)).accepts P s ↔
      CanDrop (fun a => handle .deep h (k a)) s ∧ P v s := by
  simp only [handle,hit,clauseMeaning,Tree.pre,Mode.select]

theorem stop_shallow_iff (h : Handler Op Answer X Y X) (k : Answer op → T X)
    (hit : h.clause op = some (.ret (.stop v))) (P : Post Y) (s : State) :
    (handle .shallow h (.ask op k)).accepts P s ↔
      (Nonempty (Answer op) ∧ ∀ a, (k a).identityPath ∧ (k a).pre (fun _ _ => True) s) ∧ P v s := by
  simp only [handle,hit,clauseMeaning,Tree.pre,Mode.select,raw,CanDrop]

theorem resume_deep_iff (h : Handler Op Answer X Y Y) (k : Answer op → T X)
    (hit : h.clause op = some (.ret (.resume a after))) (P : Post Y) (s : State) :
    (handle .deep h (.ask op k)).accepts P s ↔
      (handle .deep h (k a)).accepts (fun z => (after z).pre P) s := by
  simp [handle,hit,clauseMeaning,Tree.pre,Mode.select]

def repeatOp (op : Op) : Nat → T X → T X
  | 0, p => p
  | n+1, p => .ask op fun _ => repeatOp op n p

/-- Any positive number of immediately stopping operations has the same
    emitted return. The obligation of the original tail survives them all. -/
theorem repeated_stop (h : Handler Op Answer X Y Y) [Nonempty (Answer op)]
    (hit : h.clause op = some (.ret (.stop v))) (n : Nat) (p : T X) (P : Post Y) (s : State) :
    (handle .deep h (repeatOp op (n+1) p)).code = .ret v ∧
    ((handle .deep h (repeatOp op (n+1) p)).accepts P s ↔
      ((handle .deep h p).code.identityPath ∧ (handle .deep h p).accepts (fun _ _ => True) s) ∧ P v s) := by
  have answers : Nonempty (Answer op) := inferInstance
  have identity (j : Nat) :
      ((handle .deep h (repeatOp op j p)).code.identityPath ∧
       (handle .deep h (repeatOp op j p)).accepts (fun _ _ => True) s) ↔
      ((handle .deep h p).code.identityPath ∧ (handle .deep h p).accepts (fun _ _ => True) s) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      have emitted : (handle .deep h (repeatOp op (j+1) p)).code = .ret v := by
        simp only [repeatOp,handle,hit,clauseMeaning,Tree.bind,openUse]
      rw [emitted]
      simp [Tree.identityPath,repeatOp,stop_deep_iff h _ hit,CanDrop,answers,ih]
  constructor
  · simp only [repeatOp,handle,hit,clauseMeaning,Tree.bind,openUse]
  · simp [repeatOp,stop_deep_iff h _ hit,CanDrop,answers,identity]

private def Factors (v : Meaning Op Answer X) :=
  ∀ P Q s, v.accepts (both P Q) s ↔ v.accepts P s ∧ v.code.pre Q s

private theorem raw_factors (p : T X) : Factors (raw p) := fun P Q s => pre_and p P Q s

private theorem clause_factors (c : T (Use Op Answer A Z Y)) (k : A → Meaning Op Answer Z)
    (tails : ∀ a, Factors (k a)) : Factors (clauseMeaning c k) := by
  intro P Q captured
  let guard (use : Use Op Answer A Z Y) (now : State) := match use with
    | .stop v => CanDrop k captured ∧ P v now
    | .resume a after => now = captured ∧ (k a).accepts (fun z => (after z).pre P) now
  have point (use : Use Op Answer A Z Y) (now : State) :
      (match use with
       | .stop v => CanDrop k captured ∧ both P Q v now
       | .resume a after => now = captured ∧ (k a).accepts (fun z => (after z).pre (both P Q)) now) ↔
      guard use now ∧ (openUse k use).pre Q now := by
    cases use with
    | stop v => simp [guard,openUse,Tree.pre,both,and_assoc]
    | resume a after =>
      have post : (fun z => (after z).pre (both P Q)) =
          both (fun z => (after z).pre P) (fun z => (after z).pre Q) := by
        funext z s; exact propext (pre_and (after z) P Q s)
      simp only [guard,openUse,pre_bind,post,and_assoc]
      exact and_congr_right fun _ => tails a _ _ now
  simp only [clauseMeaning,pre_bind,point]
  exact pre_and c guard (fun use => (openUse k use).pre Q) captured

private theorem handle_factors (m : Mode X Y Z) (h : Handler Op Answer X Y Z) (t : T X) :
    Factors (handle m h t) := by
  induction t with
  | ret v => exact raw_factors _
  | act a p ih =>
    intro P Q s
    exact next_factors (ih P Q)
  | recv p ih =>
    intro P Q s
    simp only [handle,hostReceive,Tree.pre,ih _ P Q,forall_and]
    exact next_and ..
  | ask o p ih =>
    cases eq : h.clause o with
    | none => intro P Q s; simp only [handle,eq,forward,Tree.pre,ih _ P Q,forall_and]
    | some c =>
      simp only [handle,eq]
      apply clause_factors
      cases m with
      | deep => exact ih
      | shallow => exact fun _ => raw_factors _

/-- Once one-shot admission holds, the emitted computation determines
    every application postcondition. -/
theorem erasure_exact (m : Mode X Y Z) (h : Handler Op Answer X Y Z) (t : T X)
    (P : Post Y) (s : State) :
    (handle m h t).accepts P s ↔
      (handle m h t).accepts (fun _ _ => True) s ∧ (handle m h t).code.pre P s := by
  have e : both (fun _ _ => True) P = P := by funext x u; simp [both]
  have f := handle_factors m h t (fun _ _ => True) P s
  rw [e] at f
  exact f

/-- On precisely the states on which the emitted actions can run, every
    postcondition-independent acceptance test must agree with one-shot
    admission. Outside this domain the emitted code already rejects. -/
theorem guard_iff (m : Mode X Y Z) (h : Handler Op Answer X Y Z) (t : T X) (G : State → Prop) :
    (∀ P s, (handle m h t).accepts P s ↔ G s ∧ (handle m h t).code.pre P s) ↔
    ∀ s, (handle m h t).code.pre (fun _ _ => True) s →
      (G s ↔ (handle m h t).accepts (fun _ _ => True) s) := by
  constructor
  · intro all s runs
    exact ⟨fun g => (all _ s).mpr ⟨g,runs⟩, fun ok => ((all _ s).mp ok).1⟩
  · intro agree P s
    rw [erasure_exact]
    constructor
    · rintro ⟨ok,hp⟩
      exact ⟨(agree s (pre_mono _ (fun _ _ _ => True.intro) hp)).mpr ok,hp⟩
    · rintro ⟨g,hp⟩
      exact ⟨(agree s (pre_mono _ (fun _ _ _ => True.intro) hp)).mp g,hp⟩

/-- Handlers that immediately resume each matching operation need no extra
    admission condition. The code after resumption can still perform effects. -/
theorem immediate_iff (m : Mode X Y Z) (h : Handler Op Answer X Y Z)
    (uses : ∀ op, h.clause op = none ∨ ∃ a after, h.clause op = some (.ret (.resume a after)))
    (t : T X) (P : Post Y) (s : State) :
    (handle m h t).accepts P s ↔ (handle m h t).code.pre P s := by
  induction t generalizing P s with
  | ret => rfl
  | act a p ih =>
    simp only [handle,hostAction,Tree.pre,next]
    cases a.advance s <;> simp only [ih]
  | recv p ih =>
    simp only [handle,hostReceive,Tree.pre,next]
    cases (Action.recv .bool).advance s <;> simp only [ih]
  | ask op p ih =>
    rcases uses op with miss | ⟨a,after,hit⟩
    · simp only [handle,miss,forward,Tree.pre,ih]
    · cases m with
      | deep => simp [handle,hit,clauseMeaning,Tree.pre,Tree.bind,Mode.select,openUse,pre_bind,ih]
      | shallow => simp [handle,hit,clauseMeaning,Tree.pre,Tree.bind,Mode.select,openUse,pre_bind,raw]

def liftEndpoint : Branch.Program → T Value
  | .pure v => .ret v
  | .seq a p => .act a (liftEndpoint p)
  | .receive y n => .recv fun b => if b then liftEndpoint y else liftEndpoint n

def endpoint : T Value → Option Branch.Program
  | .ret v => some (.pure v)
  | .act a p => (endpoint p).map (.seq a)
  | .recv p => (endpoint (p true)).bind fun y => (endpoint (p false)).map (.receive y)
  | .ask _ _ => none

theorem endpoint_lift (p : Branch.Program) : endpoint (liftEndpoint (Op := Op) (Answer := Answer) p) = some p := by
  induction p <;> simp_all [endpoint,liftEndpoint]

theorem endpoint_exact (t : T Value) (p : Branch.Program) :
    endpoint t = some p ↔ t = liftEndpoint p := by
  constructor
  · intro ok
    induction t generalizing p with
    | ret v => cases ok; rfl
    | act a t ih =>
      obtain ⟨q,accepted,rfl⟩ := Option.map_eq_some_iff.mp ok
      exact congrArg (Tree.act a) (ih _ accepted)
    | recv k ih =>
      obtain ⟨y,yes,rest⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨n,no,rfl⟩ := Option.map_eq_some_iff.mp rest
      apply congrArg Tree.recv
      funext b
      cases b <;> first | exact ih false _ no | exact ih true _ yes
    | ask => cases ok
  · rintro rfl; exact endpoint_lift _

theorem endpoint_pre (p : Branch.Program) (s : State) (out : Result) :
    (liftEndpoint (Op := Op) (Answer := Answer) p).pre (fun v last => (⟨v.type,last⟩ : Result) = out) s ↔
      Branch.Typed p s out := by
  induction p generalizing s with
  | pure v =>
    constructor
    · intro h; cases h; exact .pure
    · intro h; cases h; rfl
  | seq a p ih =>
    rw [liftEndpoint,Tree.pre,next_valid]
    constructor
    · rintro ⟨u,h,rest⟩; exact .seq h ((ih u).mp rest)
    · intro h; cases h with | seq first rest => exact ⟨_,first,(ih _).mpr rest⟩
  | receive y n iy ino =>
    rw [liftEndpoint,Tree.pre,next_valid]
    constructor
    · rintro ⟨u,h,all⟩
      exact .receive h ((iy u).mp (all true)) ((ino u).mp (all false))
    · intro h
      cases h with
      | receive a yes no =>
        exact ⟨_,a,fun b => by cases b <;> first | exact (iy _).mpr yes | exact (ino _).mpr no⟩

theorem endpoint_admission (m : Mode X Value Z) (h : Handler Op Answer X Value Z)
    (t : T X) (s : State) (out : Result) (closed : endpoint (handle m h t).code = some graph) :
    (handle m h t).accepts (fun v last => (⟨v.type,last⟩ : Result) = out) s ↔
      (handle m h t).accepts (fun _ _ => True) s ∧ Branch.Typed graph s out := by
  rw [erasure_exact,(endpoint_exact ..).mp closed,endpoint_pre]

/-- At a live endpoint, characterize both acceptance of the replacement
    handler and every observable physical prefix. Outstanding loans remain
    in the same ledger. The converse uses the freely responding host model. -/
theorem replacement_iff (m : Mode X Value Z) (h : Handler Op Answer X Value Z) (t : T X)
    (old : Branch.Typed p s out) (wf : s.WF) (fresh : EndpointBehavior.Fresh s life)
    (closed : endpoint (handle m h t).code = some q) :
    ((handle m h t).accepts (fun v last => (⟨v.type,last⟩ : Result) = out) s ∧
      HandlerCut.Equivalent loans s life p q) ↔
    (handle m h t).accepts (fun _ _ => True) s ∧
      EndpointBehavior.normal p = EndpointBehavior.normal q := by
  rw [endpoint_admission m h t s out closed,EndpointBehavior.physical_iff old wf fresh]
  exact ⟨fun ⟨⟨safe,_⟩,eq⟩ => ⟨safe,eq⟩,
    fun ⟨safe,eq⟩ => ⟨⟨safe,EndpointBehavior.typed_of_equal eq old⟩,eq⟩⟩

end Koto.EffectHandler
