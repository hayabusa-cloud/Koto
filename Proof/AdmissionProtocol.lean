import Proof.LoanAuthority

/-! Admission and retirement at independent sites for one physical incarnation.
    Issued permissions are bearer grants. Delivery can wait until submission;
    sealing never recalls an already issued permission. -/
namespace Koto.LoanAuthority
open Lifetime (Key)
open Sequence (Resource)

inductive Phase where | openGate | sealedGate | reported
  deriving DecidableEq, Repr

structure Gate where
  phase : Phase := .openGate
  pins : List Key := []
  deriving DecidableEq, Repr

def Gate.report (g : Gate) : Option (List Key) :=
  if g.phase = .reported then some g.pins else none

inductive Message where
  | grant (q : Key)
  | forget (q : Key)
  | seal
  | report (keys : List Key)
  deriving DecidableEq, Repr

def Gate.receive (g : Gate) (done_ : List Key) : Message → Option Gate
  | .grant q => if g.phase = .openGate then some { g with pins := q :: g.pins } else none
  | .forget q => if g.phase = .openGate ∧ q ∈ done_ then
      some { g with pins := g.pins.filter (· != q) } else none
  | .seal => if g.phase = .openGate then some { g with phase := .sealedGate } else some g
  | .report keys => if g.phase ≠ .openGate ∧ (∀ q ∈ keys, q ∈ g.pins) ∧ (∀ q ∈ g.pins, q ∈ keys) then
      some (if g.phase = .reported then g else ⟨.reported,keys⟩) else none

private theorem receive_laws {g dst : Gate} {done_ : List Key} {m : Message}
    (ok : g.receive done_ m = some dst) :
    (∀ q ∉ done_, q ∈ g.pins → q ∈ dst.pins) ∧
    (∀ ks, g.report = some ks → dst.report = some ks) := by
  cases g with
  | mk phase pins =>
    cases phase <;> cases m <;> simp_all [Gate.receive, Gate.report]
    all_goals first | subst dst | obtain ⟨_,_,hEq⟩ := ok; subst dst | obtain ⟨h,hEq⟩ := ok; subst dst
    all_goals simp
    · exact fun _ _ h => Or.inr h
    · intro q unfinished mem
      exact ⟨mem, fun eq => unfinished (eq ▸ h)⟩
    · exact fun q _ => h.2 q

structure Net where
  gates : Nat → Gate := fun _ => {}
  disposed : List Key := []
  learned : List Key := []
  ledger : Lifetime.State := {}

def Net.view (s : Net) : View := ⟨fun i => (s.gates i).report, fun q => decide (q ∈ s.learned)⟩

def Net.withGate (s : Net) (site : Nat) (g : Gate) : Net :=
  { s with gates := fun i => if i = site then g else s.gates i }

def grants (gates : Nat → Gate) (r : Route) (q : Key) : Bool :=
  r.sites.all fun i => decide (q ∈ (gates i).pins)

/-- The submitting party presents permissions for a complete route. It can
    use them after every gate has sealed, without contacting the retiree. -/
def eligible (routes : List Route) (kind : Kind) (gates : Nat → Gate) (q : Key) : Bool :=
  match kind q with
  | none => true
  | some k => routes.any fun r => r.kind == k && grants gates r q

def focusLoans (focus : Resource) (kind : Kind) (q : Key) : List Resource :=
  if (kind q).isSome then [focus] else []

inductive Op where
  | site (i : Nat) (message : Message)
  | withdraw (q : Key)
  | learn (q : Key)
  | physical (e : Lifetime.Event)
  deriving DecidableEq, Repr

def Op.physicalEvents : Op → List Lifetime.Event
  | .site _ _ | .withdraw _ | .learn _ => []
  | .physical e => [e]

def keep (focus : Resource) : Lifetime.Event → Bool
  | .admit _ | .result _ | .cancel _ | .cqe _ _ => true
  | .release r => r == focus

def advance (focus : Resource) (kind : Kind) (routes : List Route) (s : Net) : Op → Option Net
  | .site i m => ((s.gates i).receive s.disposed m).map (s.withGate i)
  | .withdraw q => if q ∉ s.ledger.issued then some { s with disposed := q :: s.disposed } else none
  | .learn q => if q ∈ s.disposed then some { s with learned := q :: s.learned } else none
  | .physical (.admit q) =>
    if q ∉ s.ledger.issued ∧ q ∉ s.disposed ∧ eligible routes kind s.gates q then
      some { s with ledger := { s.ledger with issued := q :: s.ledger.issued, live := q :: s.ledger.live } }
    else none
  | .physical (.result q) => if q ∈ s.ledger.live then
      some { s with ledger := { s.ledger with results := q :: s.ledger.results } } else none
  | .physical (.cancel q) => if q ∈ s.ledger.live then
      some { s with ledger := { s.ledger with cancellations := q :: s.ledger.cancellations } } else none
  | .physical (.cqe q more) => if q ∈ s.ledger.live then
      some { s with ledger := s.ledger.complete q more, disposed := if more then s.disposed else q :: s.disposed }
    else none
  | .physical (.release r) =>
    if r = focus ∧ r ∉ s.ledger.retired ∧ obstruction kind s.view routes = none then
      some { s with ledger := { s.ledger with retired := r :: s.ledger.retired } } else none

structure Valid (focus : Resource) (kind : Kind) (routes : List Route) (s : Net) : Prop where
  learned : ∀ q ∈ s.learned, q ∈ s.disposed
  live : ∀ q ∈ s.ledger.live, q ∈ s.ledger.issued ∧ q ∉ s.disposed ∧ eligible routes kind s.gates q
  retired : focus ∈ s.ledger.retired → obstruction kind s.view routes = none

theorem initial (focus : Resource) (kind : Kind) (routes : List Route) :
    Valid focus kind routes {} := by constructor <;> simp

private theorem excluded {focus : Resource} {kind : Kind} {routes : List Route} {s : Net} {q : Key}
    (valid : Valid focus kind routes s) (ready : obstruction kind s.view routes = none)
    (undone : q ∉ s.disposed) (allowed : eligible routes kind s.gates q = true) :
    kind q = none := by
  cases hk : kind q with
  | none => rfl
  | some k =>
    simp [eligible, hk, grants] at allowed
    obtain ⟨r,mem,typed,held⟩ := allowed
    apply False.elim (((obstruction_exact ..).mp ready r mem).2 q _)
    apply (possible_iff ..).mpr
    refine ⟨hk.trans (by rw [typed]), by simpa [Net.view] using fun h => undone (valid.learned q h), ?_⟩
    intro i member ks report
    simp only [Net.view, Gate.report] at report
    split at report <;> cases report
    exact held i member

private theorem eligible_mono {routes : List Route} {kind : Kind} {g h : Nat → Gate} {q : Key}
    (more : ∀ i, q ∈ (g i).pins → q ∈ (h i).pins)
    (yes : eligible routes kind g q = true) : eligible routes kind h q = true := by
  cases hk : kind q with
  | none => simp [eligible, hk]
  | some k =>
    simp [eligible, hk, grants] at yes ⊢
    obtain ⟨r,mem,typed,holds⟩ := yes
    exact ⟨r,mem,typed,fun i hi => more i (holds i hi)⟩

private theorem valid_gate {focus : Resource} {kind : Kind} {routes : List Route} {s : Net} {i : Nat}
    {m : Message} {next : Gate} (valid : Valid focus kind routes s)
    (ok : (s.gates i).receive s.disposed m = some next) : Valid focus kind routes (s.withGate i next) := by
  obtain ⟨pins,reports⟩ := receive_laws ok
  refine ⟨valid.learned, ?_, fun retired => stable (valid.retired retired) ⟨?_, fun _ h => h⟩⟩
  · intro q live
    obtain ⟨issued,undone,held⟩ := valid.live q live
    refine ⟨issued,undone,eligible_mono (q := q) (fun j old => ?_) held⟩
    by_cases eq : j = i
    · simpa [Net.withGate, eq] using pins q undone (eq ▸ old)
    · simpa [Net.withGate, eq] using old
  · intro j ks old
    by_cases eq : j = i
    · simpa [Net.view, Net.withGate, eq] using reports ks (eq ▸ old)
    · simpa [Net.view, Net.withGate, eq] using old

/-- The retiree never tests the global live set, and the submitter never reads
    the retiree's state. Their local tests imply the ordinary lifetime step. -/
theorem step_sound {focus : Resource} {kind : Kind} {routes : List Route} {s t : Net} {op : Op}
    (valid : Valid focus kind routes s) (ok : advance focus kind routes s op = some t) :
    Valid focus kind routes t ∧ Lifetime.Run (focusLoans focus kind) s.ledger op.physicalEvents t.ledger := by
  cases op with
  | site i m =>
    obtain ⟨g,localStep,rfl⟩ := Option.map_eq_some_iff.mp ok
    exact ⟨valid_gate valid localStep, .nil⟩
  | withdraw q =>
    simp only [advance] at ok; split at ok <;> try contradiction
    rename_i fresh; cases ok
    refine ⟨⟨fun k h => List.mem_cons_of_mem _ (valid.learned k h), ?_, valid.retired⟩, .nil⟩
    intro k h
    obtain ⟨issued,undone,held⟩ := valid.live k h
    exact ⟨issued, fun mem => (List.mem_cons.mp mem).elim (fun eq => fresh (eq ▸ issued)) undone,held⟩
  | learn q =>
    simp only [advance] at ok; split at ok <;> try contradiction
    rename_i disposed; cases ok
    refine ⟨⟨?_,valid.live, fun h => stable (valid.retired h) ⟨fun _ _ old => old, ?_⟩⟩, .nil⟩
    · intro k mem
      rcases List.mem_cons.mp mem with rfl | prior
      · exact disposed
      · exact valid.learned k prior
    · simp [Net.view]; exact fun _ _ => Or.inr ‹_›
  | physical event =>
    cases event with
    | admit q =>
      simp only [advance] at ok; split at ok <;> try contradiction
      rename_i cond; cases ok
      obtain ⟨fresh,undone,held⟩ := cond
      refine ⟨⟨valid.learned, ?_,valid.retired⟩, .cons (.admit fresh ?_) .nil⟩
      · intro k h
        rcases List.mem_cons.mp h with rfl | prior
        · exact ⟨List.mem_cons_self,undone,held⟩
        · obtain ⟨issued,alive,old⟩ := valid.live k prior
          exact ⟨List.mem_cons_of_mem _ issued,alive,old⟩
      · intro r loan retired
        cases hk : kind q with
        | none => simp [focusLoans, hk] at loan
        | some k =>
          have eq : r = focus := by simpa [focusLoans,hk] using loan
          have := excluded valid (valid.retired (eq ▸ retired)) undone held
          simp [hk] at this
    | result q =>
      simp only [advance] at ok; split at ok <;> try contradiction
      rename_i mem; cases ok
      exact ⟨⟨valid.learned,valid.live,valid.retired⟩,.cons (.result mem) .nil⟩
    | cancel q =>
      simp only [advance] at ok; split at ok <;> try contradiction
      rename_i mem; cases ok
      exact ⟨⟨valid.learned,valid.live,valid.retired⟩,.cons (.cancel mem) .nil⟩
    | cqe q more =>
      simp only [advance] at ok; split at ok <;> try contradiction
      rename_i mem; cases ok
      cases more with
      | true => exact ⟨valid, .cons (.cqe mem) .nil⟩
      | false =>
        refine ⟨⟨fun k h => List.mem_cons_of_mem _ (valid.learned k h), ?_,valid.retired⟩, .cons (.cqe mem) .nil⟩
        intro k live
        obtain ⟨prior,ne⟩ := List.mem_filter.mp live
        obtain ⟨issued,undone,held⟩ := valid.live k prior
        exact ⟨issued, fun h => (List.mem_cons.mp h).elim (by simpa using ne) undone,held⟩
    | release r =>
      simp only [advance] at ok; split at ok <;> try contradiction
      rename_i cond; cases ok
      obtain ⟨rfl,fresh,ready⟩ := cond
      refine ⟨⟨valid.learned,valid.live,fun _ => ready⟩,.cons (.release ?_ fresh) .nil⟩
      intro q live
      obtain ⟨_,undone,held⟩ := valid.live q live
      simp [focusLoans, excluded valid ready undone held]

def run (focus : Resource) (kind : Kind) (routes : List Route) : Net → List Op → Option Net
  | s, [] => some s
  | s, op :: tail => (advance focus kind routes s op).bind (fun t => run focus kind routes t tail)

private theorem append_run {loans : Lifetime.Loans} {s m t : Lifetime.State} {xs ys : List Lifetime.Event}
    (left : Lifetime.Run loans s xs m) (right : Lifetime.Run loans m ys t) :
    Lifetime.Run loans s (xs ++ ys) t := by
  induction left with
  | nil => exact right
  | cons head _ ih => exact .cons head (ih right)

theorem run_sound {focus : Resource} {kind : Kind} {routes : List Route} {s t : Net} {ops : List Op}
    (valid : Valid focus kind routes s) (ok : run focus kind routes s ops = some t) :
    Valid focus kind routes t ∧
      Lifetime.Run (focusLoans focus kind) s.ledger (ops.flatMap Op.physicalEvents) t.ledger := by
  induction ops generalizing s with
  | nil => cases ok; exact ⟨valid,.nil⟩
  | cons op tail ih =>
    obtain ⟨mid,first,rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨midValid,one⟩ := step_sound valid first
    obtain ⟨last,later⟩ := ih midValid rest
    exact ⟨last, append_run one later⟩

def evidence (focus : Resource) (kind : Kind) (routes : List Route) (ops : List Op) :
    Option (Option (Route × Obstacle)) :=
  (run focus kind routes {} ops).map fun s => obstruction kind s.view routes

theorem evidence_sound {focus : Resource} {kind : Kind} {routes : List Route} {ops : List Op}
    {verdict : Option (Route × Obstacle)} (passed : evidence focus kind routes ops = some verdict) :
    ∃ s, run focus kind routes {} ops = some s ∧ Valid focus kind routes s ∧
      Lifetime.Run (focusLoans focus kind) {} (ops.flatMap Op.physicalEvents) s.ledger ∧
      obstruction kind s.view routes = verdict := by
  obtain ⟨s,ran,rfl⟩ := Option.map_eq_some_iff.mp passed
  obtain ⟨valid,physical⟩ := run_sound (initial ..) ran
  exact ⟨s,ran,valid,physical,rfl⟩

theorem clear_excludes_submission {focus : Resource} {kind : Kind} {routes : List Route} {s : Net}
    (valid : Valid focus kind routes s) (ready : obstruction kind s.view routes = none)
    {q : Key} (borrows : (kind q).isSome) :
    advance focus kind routes s (.physical (.admit q)) = none := by
  simp only [advance]
  split
  · rename_i allowed
    simp [excluded valid ready allowed.2.1 allowed.2.2] at borrows
  · rfl

end Koto.LoanAuthority
