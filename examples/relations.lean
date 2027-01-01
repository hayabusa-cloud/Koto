import Proof.Audit

/-! Change both a value representation and the order of worker and owner
    steps. Use the kernel's relation for terms and handlers. -/
namespace Koto.Examples.Relations
open Kernel Kernel.Relational
open Kernel.Sites (compile label signal Command)
open Independent (Merge)

variable {V U W D : Type} {R : V → U → Prop}
  {P : Program V} {Q : Program U} {g : Gate V W} {k : Gate U W}
  {loans : Lifetime.Loans}

def Agree (R : V → U → Prop) (f : V → α) (g : U → α) :=
  ∀ ⦃x y⦄, R x y → f x = g y

theorem accepts (h : Match R x y) : x.isSome = y.isSome := by cases h <;> rfl

theorem delivered (env : Programs R P Q) (terms : Terms R p q) (stacks : Frames R xs ys) :
    Terms R (deliver P p a xs r) (deliver Q q a ys r) := by
  unfold deliver
  split
  · exact stacks.plug (.ret (.lit (env.reply _ _)))
  · exact terms

theorem endpoint_merge (R : V → U → Prop)
    (left : OutcomeJoin.Algebra V) (right : OutcomeJoin.Algebra U)
    (p : OutcomeJoin.Conflict left) (q : OutcomeJoin.Conflict right)
    (compatible : OutcomeJoin.Preserves R left.merge right.merge)
    (policy : OutcomeJoin.Related R p.result q.result)
    (x : Atoms (OutcomeJoin.Related R) a b) (y : Atoms (OutcomeJoin.Related R) c d) :
    Atoms (OutcomeJoin.Related R) (.pair (OutcomeJoin.join left p) a c)
      (.pair (OutcomeJoin.join right q) b d) :=
  .pair ((OutcomeJoin.related_join_iff ..).mpr ⟨compatible,policy⟩) x y

/-- External observations retain the operation, the visible payload and
    the difference between a pending operation and a parked continuation. -/
inductive View (D : Type) where
  | rejected
  | invalid
  | next
  | returned (value : D)
  | request (name : Op) (value : D)
  | parked (name : Op) (value : D)
  | action (a : Sequence.Action)

def publicDecision (f : V → D) : Decision V → View D
  | .done v => .returned (f v)
  | .next _ => .next
  | .save o v _ => .request o (f v)
  | .action a _ => .action a
  | .invalid => .invalid

def view (f : V → D) : Sites.Instruction V → View D
  | .ready d => publicDecision f d
  | .parked o v _ => .parked o (f v)

def observe (P : Program V) (f : V → D) (n : Option (Node V W)) : View D :=
  ((n.map (compile P)).map fun u => view f u.1.1).getD .rejected

theorem visible (env : Programs R P Q) (readout : Agree R f j)
    {x : Option (Node V W)} {y : Option (Node U W)} (outputs : Match (Nodes R) x y) :
    observe P f x = observe Q j y := by
  cases outputs with
  | none => rfl
  | both state =>
    cases state with
    | atCut pos =>
      cases pos with
      | parked arg => exact congrArg _ (readout arg)
      | @active p q terms =>
        change publicDecision f (inspect P p) = publicDecision j (inspect Q q)
        have obs := inspection env terms
        generalize inspect P p = a, inspect Q q = b at obs ⊢
        cases obs with
        | done h | save h _ => simp only [publicDecision,readout h]
        | _ => rfl

theorem adequacy (env : Programs R P Q) (gate : Gates R g k)
    (terms : Terms R p q) (args : Env R σ δ) (stacks : Frames R fs gs)
    (inputs : History R xs ys) (clock : Clock W) (host : Installed.Host)
    (loans : Lifetime.Loans) {f : V → D} {j : U → D} (readout : Agree R f j) :
    observe P f (execute P g loans ⟨.active (plug fs (p.sub σ)),clock,host⟩ xs) =
    observe Q j (execute Q k loans ⟨.active (plug gs (q.sub δ)),clock,host⟩ ys) :=
  visible env readout (fundamental env gate terms args stacks inputs clock host loans)

def worker (c : Command V W) := label (.inl c)

private theorem same_signal {a : Command V W} {b : Command U W}
    (related : Labels R (worker a) (worker b)) : signal a = signal b := by
  cases a <;> cases b <;> cases related <;> rfl

/-- Each worker may resume with different private data. The shared
    release word is determined even before checking either execution. -/
private theorem align {cs : List (Command V W)} {ds : List (Command U W)}
    (left : Merge signal cs os es) (related : History R (cs.map worker) (ds.map worker)) :
    ∃ fs, Merge signal ds os fs ∧ History R (es.map label) (fs.map label) := by
  induction left generalizing ds with
  | nil =>
    cases ds with
    | nil => exact ⟨_,.nil,.nil⟩
    | cons => cases related
  | owner _ ih =>
    obtain ⟨_,order,matched⟩ := ih related
    exact ⟨_,.owner order,.cons .io matched⟩
  | worker eq _ ih | joint eq _ ih =>
    cases ds with
    | nil => cases related
    | cons b bs =>
      cases related with
      | cons head tail =>
        obtain ⟨_,order,matched⟩ := ih tail
        rw [same_signal head] at eq
        first
        | exact ⟨_,.worker eq order,.cons head matched⟩
        | exact ⟨_,.joint eq order,.cons head matched⟩

theorem reorder {cs : List (Command V W)} (a : Merge signal cs os es)
    (b : Merge signal cs os fs) (x : Node V W) :
    (execute P g loans x (es.map label)).map (compile P) =
    (execute P g loans x (fs.map label)).map (compile P) := by
  apply Option.ext
  rintro ⟨u,h⟩
  rw [Option.map_eq_some_iff,Option.map_eq_some_iff,Sites.exact_cut a,Sites.exact_cut b]

/-- The observer sees the host, clock and next public action. Neither
    the representation change nor a new interleaving can change them. -/
def inspectCut (P : Program V) (f : V → D) (x : Option (Node V W)) :=
  (x.map (compile P)).map fun u => (view f u.1.1,u.1.2,u.2)

theorem independent {cs : List (Command V W)} {ds : List (Command U W)}
    (env : Programs R P Q) (gate : Gates R g k) (nodes : Nodes R x y)
    (related : History R (cs.map worker) (ds.map worker))
    (a : Merge signal cs os es) (b : Merge signal ds os fs)
    (loans : Lifetime.Loans) {f : V → D} {j : U → D} (readout : Agree R f j) :
    inspectCut P f (execute P g loans x (es.map label)) =
    inspectCut Q j (execute Q k loans y (fs.map label)) := by
  obtain ⟨ts,order,hist⟩ := align a related
  unfold inspectCut
  rw [reorder b order]
  have link := execute_related (loans := loans) env gate nodes hist
  have seen := visible env readout link
  generalize execute P g loans x (es.map label) = l, execute Q k loans y (ts.map label) = r at *
  cases link with
  | none => rfl
  | both hit =>
    cases hit
    simp only [observe,Option.map_some,Option.getD_some] at seen
    simp only [Option.map_some,seen]
    rfl

#koto_audit endpoint_merge
#koto_audit delivered
#koto_audit reorder
#koto_audit independent

-- A representation can carry a private counter. A branch on it leaks
-- information even if both branches independently return a Boolean.
def privateCounter (x y : Bool × Nat) := x.1 = y.1

theorem cannot_branch :
    ¬ Agree privateCounter (fun x => x.2 == 0) (fun y => y.2 == 0) := by
  intro h
  have impossible : true = false := h (x := (true,0)) (y := (true,1)) rfl
  contradiction

theorem may_branch :
    Agree privateCounter (fun x => x.1) (fun y => y.1) := by intro _ _ h; exact h

#koto_audit visible
#koto_audit adequacy
#koto_audit cannot_branch
#koto_audit may_branch
end Koto.Examples.Relations

/-! A ballot has a vote and a private mark. Counting votes may keep a
    combined mark for local use. Only the vote can control a send. -/
namespace Koto.Examples.Ballot
open Kernel

abbrev Ballot := Bool × Bool

def count : Kernel.View Ballot where
  test t := t = Prod.fst
  unary _ := False
  binary f := f = fun a b => (a.1 && b.1,a.2 || b.2)

def compact : Conversion Ballot Bool := ⟨Prod.fst,fun vote => (vote,false)⟩

theorem counts (a b : Ballot) : count.Same a b ↔ a.1 = b.1 := by
  have h : count.Stable (fun x y => x.1 = y.1) := by
    constructor
    · intro x; rfl
    · rintro _ rfl _ _ r; exact r
    · intro _ impossible; cases impossible
    · rintro _ rfl x y u v r s
      change (x.1 && u.1) = (y.1 && v.1)
      rw [r,s]
  exact ⟨fun same => same _ (.ask (t := Prod.fst) rfl),h.le⟩

theorem erases : count.Keeps compact := fun x => (counts x _).mpr rfl

theorem visible : count.Public compact.encode :=
  fun x y same => (counts x y).mp same

def swap : Kernel.View Ballot where
  test _ := False
  unary f := f = Prod.swap
  binary _ := False

/-- Neither component on its own distinguishes the two marked ballots.
    Together they can branch on the mark by swapping before counting. -/
theorem separate : count.Same (true,false) (true,true) ∧
    swap.Same (true,false) (true,true) ∧ ¬ (count.link swap).Keeps compact := by
  have h : swap.Stable (fun _ _ => True) := by
    exact ⟨fun _ => trivial,fun impossible => False.elim impossible,
      fun _ _ _ _ => trivial,fun _ _ _ _ _ _ _ => trivial⟩
  refine ⟨(counts _ _).mpr rfl,h.le trivial,?_⟩
  rw [erases.reuse_iff visible]
  intro added
  have eq := added.unary (f := Prod.swap) rfl (true,false) (true,true) ((counts _ _).mpr rfl)
  exact Bool.false_ne_true ((counts _ _).mp eq)

theorem leak : (count.link swap).Probe (fun x => x.2) :=
  .map (f := Prod.swap) (t := Prod.fst) (Or.inr rfl) (.ask (Or.inl rfl))

/-- The witness works even with a constant return observer. -/
theorem offers {I : Interface Ballot}
    (uniform : I.reply (.send (.bool true)) = I.reply (.send (.bool false)))
    (P : Program Ballot) (g : Gate Ballot W) (t : Clock W) (h : Installed.Host)
    (loans : Lifetime.Loans) :
    ∃ p, (count.link swap).Client I [fun _ => True] ⟨[],some (.send .bool .end)⟩
        ⟨fun _ _ => False,I.reply (.send (.bool false)),⟨[],some .end⟩⟩ p ∧
      ∀ x, (execute P g loans ⟨.active (p.sub (single x)),t,h⟩ [.silent]).map
        (Relational.read P (fun _ => ())) = some (.offer (.send (.bool x.2)),t,h) :=
  Kernel.View.witness leak _ uniform _ _ _ P g _ t h loans

/-- Save a ballot check, convert the parked worker, then answer on the
    smaller carrier. The answer must agree with the submitted vote. -/
private def anyBallot : SortOf Ballot := fun _ => True
private def start : Sequence.State := ⟨[],some (.send .bool .end)⟩
private def finish : Port Ballot := ⟨fun _ _ => True,anyBallot,⟨[],some .end⟩⟩
private def api : Interface Ballot where
  input _ := anyBallot
  answer _ := anyBallot
  fn _ := ⟨anyBallot,start,finish.effects,anyBallot,start⟩
  region _ := ⟨finish,finish⟩
  eval _ := anyBallot
  reply _ := anyBallot

private def program : Program Ballot where
  code _ := .ret (.var 0)
  handler _ := ⟨.ret (.var 0),fun _ => none⟩
  pureValue _ := (false,false)
  reply _ b := (b,false)

private def gate : Gate Ballot Unit := ⟨fun _ _ => true,fun _ _ a b => a.1 == b.1⟩
private def send : Term Ballot :=
  .branch Prod.fst (.var 0) (.action (.send (.bool true))) (.action (.send (.bool false)))
private def submit : Term Ballot := .bind (.perform .ask (.var 0)) send
private def waiting (x : Ballot) : Node Ballot Unit :=
  ⟨.parked .ask x [.bind send],⟨(),3,1⟩,⟨[],{}⟩⟩

theorem handoff (vote mark : Bool) (loans : Lifetime.Loans) :
    let n := compact.node (waiting (vote,mark))
    let Q := compact.program program
    let check := compact.gate gate
    Safe ((count.image compact).signature api) (fun _ => True) (fun _ => .fd)
      loans [] ((count.image compact).port finish) n ∧
    execute Q check loans n [.resume 2 () vote] = none ∧
    (execute Q check loans n [.resume 3 () vote,.silent,.silent]).map
      (Relational.read Q id) =
      some (.offer (.send (.bool vote)),⟨(),4,0⟩,⟨[],{}⟩) := by
  have env : count.Admits program :=
    ⟨fun _ => trivial,fun _ => trivial,by intro _ _ _ _ e; cases e⟩
  have permits : count.Permits gate := by
    constructor
    · intro w o a x y r
      exact congrArg (fun b => b == a.1) ((counts x y).mp r)
    · intro w o a x y r
      exact congrArg (fun b => a.1 == b) ((counts x y).mp r)
  have code : Checked api program :=
    ⟨fun _ => .ret (.var rfl),fun _ => ⟨.ret (.var rfl),fun _ _ e _ => e,
      by intro _ _ _ _ _ e; cases e⟩,fun _ _ _ _ => trivial,fun _ _ => trivial⟩
  have valid : gate.Valid api (fun _ => True) :=
    ⟨fun _ _ _ _ => trivial,fun _ _ _ _ _ _ _ => trivial⟩
  have physical : Physical (fun _ => .fd) loans [] start ⟨[],{}⟩ :=
    Physical.start (s := start) (slots := fun _ => .fd)
      (by simp [Sequence.State.WF,start]) (by simp [Installed.fits,start])
  have body : count.Client api [anyBallot] start finish submit :=
    ⟨.bind (.perform (.var rfl) trivial)
      (.branch (A := anyBallot) (.var rfl) (.action .send) (.action .send)),
      trivial,rfl,trivial,trivial,trivial⟩
  have past : Run program gate loans
      ⟨.active (submit.sub (single (vote,mark))),⟨(),3,1⟩,⟨[],{}⟩⟩ [.save] (waiting (vote,mark)) :=
    .cons (.save (.bind (.perform rfl))) .nil
  have move := Kernel.View.replace erases env permits visible code.guarded valid
    trivial physical body (x := (vote,mark)) trivial past [.resume 3 () vote,.silent,.silent]
  refine ⟨move.1,?_⟩
  cases vote <;> exact ⟨rfl,rfl⟩

#koto_audit counts
#koto_audit erases
#koto_audit separate
#koto_audit offers
#koto_audit handoff
end Koto.Examples.Ballot

namespace Koto.Examples.MethodChange
open Kernel Kernel.Joint.Dispatch

/-- The first answer chooses which method to call next. -/
def caller : Term Bool :=
  .bind (.call (fun _ => 0) (.lit false))
    (.call (fun yes => if yes then 1 else 0) (.var 0))

theorem caller_typed (s : Sequence.State) :
    Typed (api s) [] requests s caller (fun _ => True) s :=
  .bind (A := fun _ => True)
    (.call (.lit (A := fun _ => True) trivial) (fun _ _ => ⟨trivial,rfl,.refl _,rfl,rfl⟩))
    (.call (.var rfl) (fun _ _ => ⟨trivial,rfl,.refl _,rfl,rfl⟩))

def gate : Gate Bool Unit := ⟨fun _ _ => true,fun _ _ _ _ => true⟩
def owner : Installed.Host := ⟨[],{}⟩
def loans : Lifetime.Loans := fun _ => []

def parked := execute (service id) gate loans
  ⟨.active caller,⟨(),0,2⟩,owner⟩ [.silent,.save]

/-- Install the opposite encoding while method zero is suspended. The
    original continuation decodes the first reply. Method one then uses
    the new encoding and decoder. -/
def afterChange (ls : List (Label Bool Unit)) :=
  let next := service (!·)
  (parked.bind fun m => switching gate loans m (ls.map fun l => (next,l))).map
    (Relational.read next id)

def secondCall : List (Label Bool Unit) :=
  [.resume 0 () true,.silent,.silent,.silent,.silent,.silent,.save]

theorem two_calls :
    afterChange [] = some (.suspended (.user 0) false,⟨(),0,2⟩,owner) ∧
    afterChange secondCall = some (.suspended (.user 1) true,⟨(),1,1⟩,owner) ∧
    afterChange (secondCall ++ [.resume 0 () false]) = none ∧
    afterChange (secondCall ++ [.resume 1 () false,.silent,.silent,.silent]) =
      some (.returned false,⟨(),2,0⟩,owner) :=
  ⟨rfl,rfl,rfl,rfl⟩

/-- Move to a different value layout while the first answer is pending.
    The second ticket is issued by the moved worker. -/
def tagged : Layout Bool (Bool × Nat) := ⟨fun b => (!b,0),fun v => !v.1,Bool.not_not⟩

def onWorker (rest : Layout.Schedule Bool Unit (Bool × Nat) (Bool × Nat)) :=
  let initial := Layout.same Bool
  let u := initial.launch (service id) ⟨.active caller,⟨(),0,2⟩,owner⟩
  let s : Layout.Schedule Bool Unit Bool (Bool × Nat) :=
    .issue .tick (.issue .save (.move tagged rest))
  (s.playWith gate initial (fun _ => service (!·)) u).map tagged.observe

def nextTicket (tail : Layout.Schedule Bool Unit (Bool × Nat) (Bool × Nat)) :=
  Layout.Schedule.issue (.resume 0 () (false,17)) (.issue .tick (.issue .tick
    (.issue .tick (.issue .tick (.issue .tick (.issue .save tail))))))

theorem migrated_calls :
    onWorker .done = some (.suspended (.user 0) false,⟨(),0,2⟩) ∧
    onWorker (nextTicket .done) = some (.suspended (.user 1) true,⟨(),1,1⟩) ∧
    onWorker (nextTicket (.issue (.resume 0 () (true,23)) .done)) = none ∧
    onWorker (nextTicket (.issue (.resume 1 () (true,23))
      (.issue .tick (.issue .tick (.issue .tick .done))))) =
        some (.returned false,⟨(),2,0⟩) :=
  ⟨rfl,rfl,rfl,rfl⟩

#koto_audit caller_typed
#koto_audit two_calls
#koto_audit migrated_calls
end Koto.Examples.MethodChange

namespace Koto.Examples.HandlerTest
open Kernel Kernel.Replacement Kernel.Replacement.Interception

/-- The gate rejects every external answer. The surrounding handler
    can still resume locally. Neither a save nor a ticket is needed. -/
def attempt (b : Bool) :=
  let m : Node Bool Unit := ⟨.active (.handle 0 (call 0 false)),clock,owner⟩
  let d := Deployment.fixed (Layout.same Bool) (answer b) (List.replicate 4 .tick)
  d.observe env m []

theorem difference :
    budget (List.replicate 4 (.tick : Sites.Command Bool Unit)) [] = 0 ∧
    attempt true = some (.returned true,clock,owner) ∧
    attempt false = some (.returned false,clock,owner) :=
  ⟨rfl,rfl,rfl⟩

#koto_audit difference
#koto_audit standalone
#koto_audit intercepted
#koto_audit different_shape
#koto_audit independent
end Koto.Examples.HandlerTest

namespace Koto.Examples.WorkerView
open Kernel Kernel.Replacement

variable {V W B : Type} {S : Kernel.View V} {P : Program V} {F : Program V → Prop}
  {E : Environment V W} {out : V → B} {t : Clock W} {h : Installed.Host} {n : Nat}

/-- Two values are interchangeable for deployed clients exactly when
    the admitted primitives cannot distinguish them. A Boolean offer
    witnesses any difference before either worker spends a ticket. -/
theorem exact (family : Family E P F n) (code : S.Admits P) (gate : S.Permits E.gate)
    (visible : S.Public out) (world : E.ambient t.world)
    (uniform : E.api.reply (.send (.bool true)) = E.api.reply (.send (.bool false)))
    (entry : Physical E.slots E.loans E.initial ⟨rs,some (.send .bool k)⟩ h)
    (A : SortOf V) (x y : Subtype A) :
    (∀ s Z p, Physical E.slots E.loans E.initial s h → S.Client E.api [A] s Z p →
      Trials ⟨E,E,rfl,S.Same,out,out⟩ F F n
        ⟨.active (p.sub (single x)),t,h⟩ ⟨.active (p.sub (single y)),t,h⟩) ↔
    S.Same x y := by
  constructor
  · intro clients q probe
    obtain ⟨p,ok,run⟩ := Kernel.View.witness probe A uniform rs k (fun _ _ => False)
      P E.gate out t h E.loans
    have agree := (clients _ _ p entry ok).reflect family.base family.base
    have eq := histories.mp agree [.silent] [.silent] (.cons .silent .nil) (Nat.zero_le _)
    change (execute P E.gate E.loans _ [.silent]).map (Relational.read P out) =
      (execute P E.gate E.loans _ [.silent]).map (Relational.read P out) at eq
    rw [run,run] at eq
    simpa using eq
  · intro same s Z p phys client
    have safe (v : Subtype A) : E.safe Z ⟨.active (p.sub (single v)),t,h⟩ :=
      ⟨world,s,phys,client.typed.beta v.property⟩
    apply (trials_iff (D := ⟨E,E,rfl,S.Same,out,out⟩) family family (safe x) (safe y)).mpr
    apply histories.mpr
    intro ls rs pair _
    exact Relational.adequacy code.programs gate.gates visible (Kernel.View.terms client.allowed)
      (Relational.single_env same) .nil pair t h E.loans

#koto_audit exact
end Koto.Examples.WorkerView
