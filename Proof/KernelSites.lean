import Proof.KernelStartup
import Proof.Independent

/-! Compile a kernel cut into a cached instruction at the worker and a
    ledger at the I/O owner. Neither party reads the other's private steps.
    A committed release is the only instruction that needs both. -/
namespace Koto.Kernel.Sites
open Installed (Host Slots)
open Sequence (Resource Action)
open Independent (Merge run actions reports)

abbrev Receipt := Lifetime.Event ⊕ Resource

def settle (loans : Lifetime.Loans) (h : Host) : Receipt → Option Host
  | .inl e => Installed.observe loans h (.host e)
  | .inr r => Installed.observe loans h (.poll (.release r) ⟨⟨0,.ok⟩,false⟩)

def release : Action → Branch.Reply → Option Resource
  | .release r, reply => if reply.observation.control = .ok then some r else none
  | _, _ => none

theorem owner_poll (loans : Lifetime.Loans) (h : Host) (a : Action) (r : Branch.Reply) :
    Installed.observe loans h (.poll a r) =
      run (settle loans) h (((release a r).map Sum.inr).toList) := by
  cases a <;> by_cases ok : r.observation.control = .ok <;>
    simp [Installed.observe,release,settle,Execution.retire,run,ok]

inductive Command (V W : Type) where
  | tick
  | save
  | resume (token : Nat) (world : W) (answer : V)
  | poll (action : Action) (reply : Branch.Reply)

variable {V W : Type}
abbrev Input (V W : Type) := Command V W ⊕ Lifetime.Event

def signal : Command V W → Option Resource
  | .poll a r => release a r
  | _ => none

def label : Input V W → Label V W
  | .inr e => .io (.host e)
  | .inl .tick => .silent
  | .inl .save => .save
  | .inl (.resume n w v) => .resume n w v
  | .inl (.poll a r) => .io (.poll a r)

def encode : Label V W → Input V W
  | .silent => .inl .tick
  | .save => .inl .save
  | .resume n w v => .inl (.resume n w v)
  | .io (.poll a r) => .inl (.poll a r)
  | .io (.host e) => .inr e

@[simp] theorem decode_encode (l : Label V W) : label (encode l) = l := by
  cases l with
  | io e => cases e <;> rfl
  | _ => rfl

inductive Instruction (V : Type) where
  | ready (instruction : Decision V)
  | parked (op : Op) (value : V) (frames : Stack V)

abbrev Worker (V W : Type) := Instruction V × Clock W

def compile (P : Program V) (m : Node V W) : Worker V W × Host :=
  ((match m.focus with
    | .active p => .ready (inspect P p)
    | .parked o v ks => .parked o v ks, m.time),m.host)

/-- A refusal returns the cached action and saved stack unchanged.
    There is no inspection of the source or the owner's loan set on retry. -/
def step (P : Program V) (g : Gate V W) : Worker V W → Command V W → Option (Worker V W)
  | (.ready (.next p),t), .tick => some (.ready (inspect P p),t)
  | (.ready (.save o v ks),t), .save => some (.parked o v ks,t)
  | (.parked o a ks,⟨w,n,k+1⟩), .resume id u v => do
    guard (n = id ∧ g.extendsTo w u ∧ g.permits u o a v)
    return (.ready (inspect P (plug ks (.ret (.lit v)))),⟨u,n+1,k⟩)
  | (.ready (.action b ks),t), .poll a r => do
    guard (a = b)
    if r.observation.control = .ok then
      return (.ready (inspect P (plug ks (.ret (.lit (P.reply a r.value))))),t)
    else return (.ready (.action b ks),t)
  | _,_ => none

variable {P : Program V} {g : Gate V W} {loans : Lifetime.Loans}

/-- Inspecting an offered action cannot have consulted a method or
    delimiter. In particular a retry needs no refresh of the cache. -/
private theorem offer {p : Term V} {a ks} (h : inspect P p = .action a ks) (Q : Program V) :
    inspect Q p = .action a ks := by
  induction p generalizing a ks with
  | action => exact h
  | bind p _ ih | handle _ p ih =>
    simp only [inspect] at h ⊢
    cases e : inspect P p <;> simp only [e] at h <;> try contradiction
    all_goals first | rw [ih e]; exact h | split at h <;> contradiction
  | _ => simp only [inspect] at h; repeat split at h <;> try contradiction

variable {Q : Program V}

private theorem poll (reply : Q.reply = P.reply) (m : Node V W) (a : Action) (r : Branch.Reply)
    (u : Worker V W) (v : Host) :
    (∃ y, advance P g loans m (.io (.poll a r)) = some y ∧ compile Q y = (u,v)) ↔
      step Q g (compile P m).1 (.poll a r) = some u ∧
      Installed.observe loans m.host (.poll a r) = some v := by
  rcases m with ⟨f,t,h⟩
  cases f with
  | parked => simp [advance,compile,step]
  | active p =>
    cases read : inspect P p <;> try simp [advance,compile,step,read]
    rename_i b ks
    by_cases eq : a = b
    · subst b
      cases obs : Installed.observe loans h (.poll a r) <;>
        by_cases ok : r.observation.control = .ok <;>
        simp [offer read Q,reply,guard,deliver,ok]
    · simp [eq,guard,Option.bind]

/-- A command consumes the decision prepared under P and prepares its
    successor under Q. Only the interpretation of replies must agree. -/
theorem command_cut (reply : Q.reply = P.reply) (m : Node V W) (c : Command V W)
    (u : Worker V W) (v : Host) :
    (∃ y, advance P g loans m (label (.inl c)) = some y ∧ compile Q y = (u,v)) ↔
      step Q g (compile P m).1 c = some u ∧
      run (settle loans) m.host ((signal c).map Sum.inr).toList = some v := by
  cases c with
  | poll a r => rw [label,poll reply,owner_poll]; rfl
  | tick | save =>
    rcases m with ⟨f,t,h⟩
    cases f with
    | parked => simp [compile,label,signal,advance,step,run]
    | active p =>
      cases read : inspect P p <;>
        simp [compile,label,signal,advance,step,run,read]
  | resume id u v =>
    rcases m with ⟨f,⟨w,n,_|k⟩,h⟩ <;> cases f <;>
      simp [compile,label,signal,advance,step,run,guard]
    split <;> simp [Option.bind]

private theorem one (m : Node V W) (e : Input V W) (u : Worker V W) (v : Host) :
    (∃ y, advance P g loans m (label e) = some y ∧ compile P y = (u,v)) ↔
      run (step P g) (compile P m).1 (actions [e]) = some u ∧
      run (settle loans) (compile P m).2 (reports signal [e]) = some v := by
  cases e with
  | inr ev =>
    rcases m with ⟨f,t,h⟩
    rw [show actions ([Sum.inr ev] : List (Input V W)) = [] from rfl]
    cases obs : Installed.observe loans h (.host ev) <;>
      simp [label,advance,obs,compile,reports,run,settle]
  | inl c =>
    rw [command_cut (Q := P) rfl]
    cases eq : signal c <;> simp [actions,reports,eq,run,compile]

private theorem translate (m : Node V W) (es : List (Input V W)) :
    run (fun x i => advance P g loans x (label i)) m es =
      execute P g loans m (es.map label) := by
  induction es generalizing m with
  | nil => rfl
  | cons e es ih => simp only [run,execute,List.map_cons,ih]

/-- An exact compiler equation, including refusals. No assumption about
    typing, a finished argument, or an installable table is required. -/
theorem exact_cut (merge : Merge signal cs os es) (m : Node V W) (u : Worker V W) (v : Host) :
    (∃ y, execute P g loans m (es.map label) = some y ∧ compile P y = (u,v)) ↔
      run (step P g) (compile P m).1 cs = some u ∧ run (settle loans) m.host os = some v := by
  rw [← translate]
  exact merge.run_iff one m u v

/-- A change of worker can discard the source spine. The single cached
    instruction, clock and owner determine all executable suffixes. -/
theorem residual {x y : Node V W} (same : compile P x = compile P y)
    (ls : List (Label V W)) :
    (execute P g loans x ls).map (compile P) = (execute P g loans y ls).map (compile P) := by
  have view (m : Node V W) (u : Worker V W) (h : Host) :=
    exact_cut (g := g) (loans := loans) (P := P) (Independent.projections signal (ls.map encode)) m u h
  have round : (ls.map encode).map label = ls := by
    rw [List.map_map,show label ∘ encode = (id : Label V W → _) from funext decode_encode,List.map_id]
  rw [round] at view
  have held : x.host = y.host := congrArg Prod.snd same
  apply Option.ext
  rintro ⟨u,h⟩
  rw [Option.map_eq_some_iff,Option.map_eq_some_iff,
    view,view,same,held]

/-- Both local checks and equality of release words are necessary and
    sufficient. The criterion only quantifies over private executions. -/
theorem realizable (cs : List (Command V W)) (os : List Receipt) (m : Node V W)
    (u : Worker V W) (v : Host) :
    (∃ es y, Merge signal cs os es ∧ execute P g loans m (es.map label) = some y ∧
        compile P y = (u,v)) ↔
      cs.filterMap signal = os.filterMap Sum.getRight? ∧
      run (step P g) (compile P m).1 cs = some u ∧ run (settle loans) m.host os = some v := by
  constructor
  · rintro ⟨es,y,merge,run,eq⟩
    exact ⟨(Independent.compatible ..).mp ⟨es,merge⟩,
      (exact_cut merge m u v).mp ⟨y,run,eq⟩⟩
  · rintro ⟨same,ran⟩
    obtain ⟨es,merge⟩ := (Independent.compatible ..).mpr same
    obtain ⟨y,ok,eq⟩ := (exact_cut merge m u v).mpr ran
    exact ⟨es,y,merge,ok,eq⟩

variable {I : Interface V} {slots : Slots} {Z : Port V} {ambient : W → Prop}

/-- Source progress, ownership and one-shot credit at every common cut.
    No local run takes a source typing derivation as input. -/
theorem soundness (checked : Guarded word I P) (gate : g.Valid I ambient)
    (start : Safe I ambient slots loans initial Z m)
    (left : run (step P g) (compile P m).1 cs = some u)
    (right : run (settle loans) m.host os = some v)
    (merge : Merge signal cs os es) :
    ∃ y, Run P g loans m (es.map label) y ∧ compile P y = (u,v) ∧
      Safe I ambient slots loans initial Z y ∧ Frontier P g loans Z y ∧
      y.time.credit + ((es.map label).map Label.spent).sum = m.time.credit ∧
      y.time.generation = m.time.generation + ((es.map label).map Label.spent).sum := by
  obtain ⟨y,ran,eq⟩ := (exact_cut merge m u v).mpr ⟨left,right⟩
  have path := (checked.execute_iff gate start).mp ran
  have safe := path.preserves_guarded checked gate start
  exact ⟨y,path,eq,safe,safe.frontier,path.account.2.1,path.account.1⟩

/-- The entry check is open in its value. All instantiations satisfying
    the argument contract retain the caller's frame during execution. -/
theorem open_entry {c : StagedExecution.Contract}
    (checked : Guarded word I P) (gate : g.Valid I ambient)
    (sup : StagedExecution.Supplies c e) (eval : StagedExecution.Evaluates e a)
    (world : ambient t.world) (fits : Installed.fits slots c.input.owned)
    (body : Typed I [Argument c readout] Z.effects c.input p Z.result Z.finish)
    (left : run (step P g) (compile P (enter p readout a t)).1 cs = some u)
    (right : run (settle loans) (enter p readout a t).host os = some v)
    (merge : Merge signal cs os es) :
    Custody c loans v ∧ ∃ y, Run P g loans (enter p readout a t) (es.map label) y ∧
      compile P y = (u,v) ∧ Safe I ambient slots loans c.input.owned Z y ∧ Frontier P g loans Z y := by
  have initial := entry (Z := Z) (loans := loans) sup eval world fits body
  obtain ⟨y,trace,eq,safe,front,_⟩ := soundness checked gate initial left right merge
  have same : y.host = v := congrArg Prod.snd eq
  exact ⟨same ▸ custody sup safe,y,trace,eq,safe,front⟩

end Koto.Kernel.Sites
