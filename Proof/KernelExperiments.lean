import Proof.KernelCache
import Proof.KernelReplacement

/-! Tests on independently executed sites are priced from their two
    local logs. The test need not supply a source history or a merge. -/
namespace Koto.Kernel.Replacement
open Independent (Merge actions reports run)
open Sites (Command Receipt label signal settle)
open Live (pair report)
open Relational (read)
open Relational.Sequencing (Agree)

variable {V W : Type} {E : Environment V W} {P Q : Program V}
  {x y : Node V W} {F : Program V → Prop} {n : Nat}

/-- Charge a release only at the worker. Its receipt is the same event. -/
def budget (cs : List (Command V W)) (os : List Receipt) :=
  price (cs.map fun c => label (.inl c)) + (os.filterMap Sum.getLeft?).length

theorem accounting {cs : List (Command V W)} (m : Merge signal cs os es) :
    price (es.map label) = budget cs os := by
  unfold budget
  induction m with
  | nil => rfl
  | worker _ _ ih | joint _ _ ih =>
    simp only [List.map_cons,price,List.filterMap_cons,Sum.getLeft?,ih,Nat.add_assoc]
  | owner _ ih =>
    simp only [List.map_cons,price,List.filterMap_cons,Sum.getLeft?,List.length_cons,ih]
    rw [show ∀ e : Lifetime.Event, (test (label (.inr e : Sites.Input V W))).charge = 1
      from fun _ => rfl]
    omega

/-- The two representations, the moves and the preparation choices
    are private. Tests constrain only the decoded worker commands. -/
structure Deployment (V W : Type) where
  start : Type
  finish : Type
  layout : Layout V start
  schedule : Layout.Schedule V W start finish
  first : Program V
  tables : Nat → Program V

namespace Deployment
variable {d : Deployment V W}

def commands (d : Deployment V W) := d.schedule.commands d.layout

def Uses (d : Deployment V W) (F : Program V → Prop) :=
  F d.first ∧ ∀ i < d.commands.length, F (d.tables i)

def observe (d : Deployment V W) (E : Environment V W) (m : Node V W) (os : List Receipt) :=
  (pair (d.schedule.playWith E.gate d.layout d.tables (d.layout.launch d.first m))
    (run (settle E.loans) m.host os)).map (report (d.schedule.last d.layout))

/-- Pick a layout and hold the table fixed. No moves are needed to
    recover every distinguishing experiment. -/
def fixed {U : Type} (L : Layout V U) (P : Program V) (cs : List (Command V W)) :
    Deployment V W := ⟨U,U,L,Live.issue L cs,P,fun _ => P⟩

@[simp] theorem fixed_commands {U : Type} (L : Layout V U) (P : Program V) (cs : List (Command V W)) :
    (fixed L P cs).commands = cs := Live.issue_commands L cs

theorem fixed_observe {U : Type} (L : Layout V U) (m : Node V W)
    (E : Environment V W) (P : Program V) {cs : List (Command V W)}
    (merge : Merge signal cs os es) :
    (fixed L P cs).observe E m os =
      (execute P E.gate E.loans m (es.map label)).map (read P id) := by
  have hm : Merge signal ((Live.issue L cs).commands L) os es := by
    rwa [Live.issue_commands]
  rw [Layout.exact L P E.gate _ hm]
  simp only [observe,fixed,Layout.Schedule.play,pair]
  cases (Live.issue L cs).playWith E.gate L (fun _ => P) (L.launch P m) <;>
    cases run (settle E.loans) m.host os <;> rfl

/-- Observe an arbitrary live run via the table that actually prepared
    each instruction. An owner-only step cannot advance this choice. -/
theorem exact (tables : ∀ Q, F Q → Table word E.api P Q)
    (all : Switches E P F n) (ok : E.safe Z x) (used : d.Uses F)
    (merge : Merge signal d.commands os es) (limit : budget d.commands os ≤ n) :
    d.observe E x os = (execute P E.gate E.loans x (es.map label)).map (read P id) := by
  obtain ⟨admit,last⟩ := Live.Cache.selected merge used.1 used.2
  have law := Live.Cache.execution (g := E.gate) (loans := E.loans) d.schedule
    (tables := d.tables) (fun i h =>
      (tables _ (used.2 i h)).reply.trans (tables _ used.1).reply.symm)
    (.ready (d.layout.start d.first x)) merge
  have src := all ok _ _ admit last (by rw [Live.Cache.labels,accounting merge]; exact limit)
  rw [Live.Cache.labels] at src
  rw [src]
  unfold observe
  generalize switching E.gate E.loans x (Live.Cache.delayed d.first d.tables es) = a,
    pair (d.schedule.playWith E.gate d.layout d.tables (d.layout.launch d.first x))
      (run (settle E.loans) x.host os) = b at *
  cases law with
  | none => rfl
  | both r => exact congrArg some r.report_eq.symm

end Deployment

variable {U B : Type} {R : V → U → Prop}

/-- A comparison uses one physical interpretation, two gates and a
    common public view. Private representations may differ. -/
structure Boundary (V U W B : Type) where
  first : Environment V W
  second : Environment U W
  common : first.loans = second.loans
  inputs : V → U → Prop
  left : V → B
  right : U → B

def Boundary.comparison (D : Boundary V U W B) (P : Program V) (Q : Program U) :
    Relational.Sequencing.Comparison V U W B :=
  ⟨P,Q,D.first.gate,D.second.gate,D.first.loans,D.left,D.right,D.inputs⟩

def Boundary.same (E : Environment V W) : Boundary V V W V := ⟨E,E,rfl,Eq,id,id⟩

open Relational (History Observation)

def project (f : V → B) (r : Observation V × Clock W × Installed.Host) :=
  (match r.1 with
  | .returned v => Observation.returned (f v)
  | .request o v => .request o (f v)
  | .suspended o v => .suspended o (f v)
  | .computing => .computing
  | .offer a => .offer a
  | .invalid => .invalid,r.2)

private theorem read_view (f : V → B) (P : Program V) :
    project (W := W) f ∘ read P id = read P f := by
  funext m
  rcases m with ⟨p|_,_,_⟩
  · cases h : inspect P p <;> simp [project,Relational.read,h]
  · rfl

private theorem equal_price {ls : List (Label V W)} (pair : History R ls rs) :
    price ls = price rs := by
  induction pair with
  | nil => rfl
  | cons h _ ih =>
    simp only [price,ih]
    cases h <;> rfl

def cmds (cs : List (Command V W)) := cs.map fun c => label (.inl c)

private theorem split {ls : List (Label V W)} (pair : History R ls rs) :
    let a := ls.map Sites.encode
    let b := rs.map Sites.encode
    reports signal a = reports signal b ∧ History R (cmds (actions a)) (cmds (actions b)) := by
  induction pair with
  | nil => exact ⟨rfl,.nil⟩
  | cons h _ ih =>
    cases h with
    | silent => exact ⟨ih.1,.cons .silent ih.2⟩
    | save => exact ⟨ih.1,.cons .save ih.2⟩
    | resume r => exact ⟨ih.1,.cons (.resume r) ih.2⟩
    | @io e =>
      cases e with
      | host => exact ⟨congrArg (List.cons _) ih.1,ih.2⟩
      | poll a r =>
        refine ⟨?_,.cons .io ih.2⟩
        simp only [List.map_cons,Sites.encode,reports,List.filterMap_cons] at ih ⊢
        rw [ih.1]
        cases e : Sites.release a r <;> simp [signal,e]

/-- The test specifies a related pair of decoded command words and a
    shared owner log. It has no access to a particular interleaving. -/
def Trials (D : Boundary V U W B) (F : Program V → Prop) (G : Program U → Prop)
    (n : Nat) (x : Node V W) (z : Node U W) : Prop :=
  ∀ (a : Deployment V W) (b : Deployment U W) os, a.Uses F → b.Uses G →
    History D.inputs (cmds a.commands) (cmds b.commands) →
    a.schedule.releases = os.filterMap Sum.getRight? → budget a.commands os ≤ n →
    (a.observe D.first x os).map (project D.left) =
    (b.observe D.second z os).map (project D.right)

variable {D : Boundary V U W B} {G : Program U → Prop} {T : Program U} {z : Node U W}

/-- A distinguishing script survives compilation. Constant deployments
    suffice for this direction, without safety or typing assumptions. -/
theorem Trials.reflect (h : Trials D F G n x z) (a : F P) (b : G T) :
    Agree (D.comparison P T) n x z := by
  apply histories.mpr
  intro ls rs pair lim
  let es := ls.map Sites.encode
  let fs := rs.map Sites.encode
  have l : es.map label = ls := by simp [es,Function.comp_def]
  have r : fs.map label = rs := by simp [fs,Function.comp_def]
  obtain ⟨same,commands⟩ := split pair
  have left := Independent.projections signal es
  have right := Independent.projections signal fs
  have law := h (.fixed (Layout.same V) P (actions es)) (.fixed (Layout.same U) T (actions fs))
    (reports signal es) ⟨a,fun _ _ => a⟩ ⟨b,fun _ _ => b⟩
    (by rw [Deployment.fixed_commands,Deployment.fixed_commands]; exact commands)
    (by simp only [Deployment.fixed,← Layout.Schedule.owner_word (Layout.same V),Live.issue_commands]
        exact (Independent.compatible ..).mp ⟨es,left⟩)
    (by rw [Deployment.fixed_commands,← accounting left,l]; exact lim)
  rw [Deployment.fixed_observe _ _ _ _ left,show reports signal es = reports signal fs from same,
    Deployment.fixed_observe _ _ _ _ right,l,r,Option.map_map,Option.map_map,read_view,read_view,
    ← D.common] at law
  exact law

/-- The base table belongs to the family. Each entry compares only
    with that base, independently of any previous or subsequent choice. -/
structure Family (E : Environment V W) (P : Program V) (F : Program V → Prop)
    (n : Nat) : Prop where
  base : F P
  valid : ∃ word, ∀ Q, F Q → Table word E.api P Q
  methods : ∀ Q, F Q → Local E P Q n

/-- Exactness for distinct source terms, private types and gates.
    Layout changes and method choices can differ on the two sides. -/
theorem trials_iff (a : Family D.first P F n) (b : Family D.second T G n)
    (ok : D.first.safe Z x) (other : D.second.safe H z) :
    Trials D F G n x z ↔ Agree (D.comparison P T) n x z := by
  refine ⟨fun h => h.reflect a.base b.base,?_⟩
  intro same l r os u v cmdsOk releases lim
  obtain ⟨es,merge⟩ := (Independent.compatible ..).mpr
    ((l.schedule.owner_word l.layout).trans releases)
  obtain ⟨fs,second,events⟩ := Joint.align merge cmdsOk
  have pay : price (es.map label) ≤ n := by rw [accounting merge]; exact lim
  have due : budget r.commands os ≤ n := by rw [← accounting second,← equal_price events]; exact pay
  obtain ⟨_,tl⟩ := a.valid
  obtain ⟨_,tr⟩ := b.valid
  rw [Deployment.exact tl (switches tl a.methods) ok u merge lim,
      Deployment.exact tr (switches tr b.methods) other v second due,
      Option.map_map,Option.map_map,read_view,read_view,← D.common]
  exact histories.mp same _ _ events pay

/-- Every safe caller can be deployed twice with independent choices. -/
def Workers (E : Environment V W) (F : Program V → Prop) (n : Nat) : Prop :=
  ∀ ⦃Z m⦄, E.safe Z m → Trials (.same E) F F n m m

/-- The local test is necessary and sufficient at exactly the same
    observation budget, even for unboundedly many silent instructions. -/
theorem workers_iff (tables : ∀ Q, F Q → Table word E.api P Q) (base : F P) :
    Workers E F n ↔ ∀ Q, F Q → Local E P Q n := by
  constructor
  · intro Qs Q member
    apply (local_iff (tables Q member)).mpr
    intro Z m ok
    exact (Qs ok).reflect base member
  · intro methods Z m ok
    have family : Family E P F n := ⟨base,⟨_,tables⟩,methods⟩
    apply (trials_iff (D := .same E) family family ok ok).mpr
    exact agree_iff.mpr fun _ _ => rfl

/-- Pick each entry independently. No single prior table has to
    contain the combination, even for mutually recursive entries. -/
def Mix (P : Program V) (F : Program V → Prop) (Q : Program V) :=
  Q.handler = P.handler ∧ Q.pureValue = P.pureValue ∧ Q.reply = P.reply ∧
    ∀ i, ∃ R, F R ∧ Q.code i = R.code i

/-- Allowing independent choices of method bodies on both workers
    requires exactly the tests for switching whole tables at source. -/
theorem composition (tables : ∀ Q, F Q → Table word E.api P Q) (base : F P) :
    Workers E (Mix P F) n ↔ Switches E P F n := by
  have sub (Q) (h : F Q) : Mix P F Q :=
    ⟨(tables Q h).handlers,(tables Q h).pureValue,(tables Q h).reply,fun _ => ⟨Q,h,rfl⟩⟩
  have valid (Q) (m : Mix P F Q) : Table word E.api P Q := by
    obtain ⟨handlers,pureValue,reply,each⟩ := m
    have checked := (tables P base).checked
    refine ⟨⟨?_,?_,?_,?_⟩,handlers,pureValue,reply⟩
    · intro i
      obtain ⟨R,h,eq⟩ := each i
      rw [eq]
      exact (tables R h).checked.code i
    · rw [handlers]; exact checked.handler
    · rw [pureValue]; exact checked.pureValue
    · rw [reply]; exact checked.reply
  rw [workers_iff valid (sub P base),switches_iff tables]
  refine ⟨fun h Q q => h Q (sub Q q),?_⟩
  intro all Q m i v ks t h Z ok
  obtain ⟨_,_,_,each⟩ := m
  obtain ⟨R,r,eq⟩ := each i
  unfold body
  rw [eq]
  exact all R r i v ks t h Z ok

/-- The original open-client contract, stated without logical or
    compilation judgments, characterizes all mixed deployments. -/
theorem clients_iff {I : Interface V} (tables : ∀ Q, F Q → Table word I P Q) (base : F P) :
    ClientAgreement I P F ↔
      ∀ {W : Type} (E : Environment V W), E.api = I → ∀ n, Workers E (Mix P F) n := by
  constructor
  · intro all W E eq n
    subst I
    exact (composition tables base).mpr (switches tables (fun _ h => of_client all base h))
  · intro workers
    apply clients tables base
    intro W E eq n
    subst I
    exact (switches_iff tables).mp ((composition tables base).mp (workers E rfl n))

/-- Equal first decisions suffice, including for actions with a retry
    path. The residual compiler transports the equality over the suffix. -/
theorem of_inspection (same : ∀ i v, inspect P (body P i v) = inspect P (body Q i v)) :
    Local E P Q n := by
  intro i v ks t h Z caller
  clear caller
  have eq : inspect P (plug ks (body P i v)) = inspect P (plug ks (body Q i v)) := by
    induction ks with
    | nil => exact same i v
    | cons k _ ih => cases k <;> simp only [plug,inspect,ih]
  let x : Node V W := ⟨.active (plug ks (body P i v)),t,h⟩
  let y : Node V W := ⟨.active (plug ks (body Q i v)),t,h⟩
  have compile : Sites.compile P x = Sites.compile P y := by simp [x,y,Sites.compile,eq]
  let L := Layout.same V
  let view := fun z : Sites.Worker V W × Installed.Host => report L (L.migrate L z.1,z.2)
  have factor : (read P id : Node V W → _) = view ∘ Sites.compile P :=
    funext fun m => L.read_eq P m (L.start P m)
  apply agree_iff.mpr
  intro ls _
  rw [factor,← Option.map_map,← Option.map_map,Sites.residual compile]

open Relational.Sequencing (Post attach)

/-- Exactly the returns reachable by the same affordable prefix can
    force a suffix obligation, even after independent redeployment. -/
theorem bind_iff {k : Term V} {j : Term U}
    (a : Family D.first P F n) (b : Family D.second T G n)
    (ok : D.first.safe Z x) (other : D.second.safe H z)
    (suffix : D.first.safe L (attach k x)) (tail : D.second.safe M (attach j z))
    (first : Trials D F G n x z) :
    Trials D F G n (attach k x) (attach j z) ↔ Post (D.comparison P T) n x z k j := by
  rw [trials_iff a b suffix tail]
  exact Relational.Sequencing.bind_iff ((trials_iff a b ok other).mp first)

/-- Structural comparisons discharge every observation budget. -/
theorem structural (base : Guarded word E.api P) (n : Nat) :
    Family E P (Joint.Update E.api P) n :=
  ⟨.refl _ _,⟨word,fun _ change => table_of_update base change⟩,
    fun _ change => of_update base change⟩

/-- An open heterogeneous typing derivation supplies both initial
    safety proofs and the relation required by the deployment test. -/
theorem fundamental {I : Joint.Signature V U} {X Z : Port (V × U)}
    {g : Gate V W} {f : Gate U W} {ambient : W → Prop} {t : Clock W}
    {left : V → B} {right : U → B}
    (env : Joint.Definitions word I P T) (gates : Joint.Gates I ambient R g f)
    (l : g.Valid I.first ambient) (r : f.Valid I.second ambient)
    (terms : Joint.Terms I Γ X.effects s p q X.result X.finish)
    (args : Joint.Assign Γ [] σ τ) (outer : Joint.Stacks I X ks js Z)
    (world : ambient t.world) (phys : Physical slots loans initial s h)
    (view : Joint.Observes I Z left right)
    (a : Family ⟨I.first,g,ambient,slots,loans,initial,l⟩ P F n)
    (b : Family ⟨I.second,f,ambient,slots,loans,initial,r⟩ T G n) :
    Trials ⟨⟨I.first,g,ambient,slots,loans,initial,l⟩,
            ⟨I.second,f,ambient,slots,loans,initial,r⟩,rfl,R,left,right⟩ F G n
      ⟨.active (plug ks (p.sub σ)),t,h⟩ ⟨.active (plug js (q.sub τ)),t,h⟩ := by
  have cut := Joint.Cut.atCut world phys (.active (outer.plug (terms.sub args)))
  apply (trials_iff _ _ cut.project.1 cut.project.2).mpr
  · exact cut.bounded env gates view n
  · exact a
  · exact b

end Koto.Kernel.Replacement
