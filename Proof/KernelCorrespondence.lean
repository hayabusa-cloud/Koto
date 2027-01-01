import Proof.KernelCache

/-! An initial typing and local proofs for changed methods justify the
    independently executed worker and owner. An instruction can predate
    both the current method table and the current layout. -/
namespace Koto.Kernel.Live
open Installed (Slots Host)
open Sequence (Resource)
open Independent (Merge run)
open Sites (Worker Command Receipt compile signal label settle)
open Joint (Cut Update uniform graph)
open Relational (Match read Observation)

variable {V U Y W : Type} {I : Interface V} {P Q : Program V} {g : Gate V W}
  {ambient : W → Prop} {slots : Slots} {loans : Lifetime.Loans}
  {initial : List Resource} {Z : Port V} {L : Layout V U}

/-- Only the proof remembers the program that filled the cache and the
    source node it inspected. The running sites retain a worker and host. -/
inductive Corresponds (I : Interface V) (P : Program V) (ambient : W → Prop)
    (slots : Slots) (loans : Lifetime.Loans) (initial : List Resource) (Z : Port V)
    (L : Layout V U) : Node V W → Worker U W × Host → Prop where
  | cached {Q : Program V} {m n : Node V W} {u : Worker U W} : Update I P Q →
      Cut (uniform Eq I) ambient slots loans initial ((graph Eq).port Z) m n →
      L.Workers (compile Q n).1 u →
      Corresponds I P ambient slots loans initial Z L m (u,n.host)

local notation "C" => Corresponds I P ambient slots loans initial Z

theorem Corresponds.safe (h : C L m y) : Safe I ambient slots loans initial Z m := by
  cases h with
  | cached _ cut _ =>
    simpa [Joint.recover_interface,Image.port,Joint.recover_sort] using cut.project.1

theorem Corresponds.read_eq (base : Guarded word I P) (h : C L m y) :
    read P id m = ((L.observe y.1).1,(L.observe y.1).2,y.2) := by
  cases h with
  | cached change cut cache =>
    exact (cut.read_eq (change.definitions base)
      ⟨fun _ _ h => h.2,fun _ _ _ _ _ h => h.2⟩).trans (L.read_eq _ _ cache)

theorem Corresponds.move (M : Layout V Y) (h : C L m y) :
    C M m (L.migrate M y.1,y.2) := by
  cases h with
  | cached change cut cache => exact .cached change cut (L.change M cache)

/-- Compare all prefixes, including refusals, for arbitrary changes of
    methods and layouts. The owner accepts only its own local trace. -/
theorem execution (base : Guarded word I P) (gate : g.Valid I ambient)
    {tables : Nat → Program V} (s : Layout.Schedule V W U Y)
    (updates : ∀ i < (s.commands L).length, Update I P (tables i)) (start : C L m (u,v))
    (merge : Merge signal (s.commands L) os es) :
    Match (C (s.last L)) (execute P g loans m (es.map label))
      (pair (s.playWith g L tables u) (run (settle loans) v os)) := by
  cases start with
  | @cached R _ n _ change cut cache =>
    obtain ⟨all,final⟩ := Cache.selected merge change updates
    have src := Joint.switches base gate cut _ all
    rw [Cache.labels] at src
    have tgt := Cache.execution (g := g) (loans := loans) s (tables := tables)
      (fun i h => (updates i h).reply.trans change.reply.symm) (.ready cache) merge
    generalize execute P g loans m (es.map label) = a,
      switching g loans n (Cache.delayed R tables es) = b,
      pair (s.playWith g L tables u) (run (settle loans) n.host os) = c at *
    cases src with
    | none => cases tgt; exact .none
    | both next =>
      cases tgt with
      | both atEnd =>
        cases atEnd with
        | ready prepared => exact .both (.cached final next prepared)

variable {tables : Nat → Program V} {s : Layout.Schedule V W U Y}

/-- Neither successful half implies success of the other. Read a result
    only at a common cut, after checking both independent runs. -/
theorem exact (base : Guarded word I P) (gate : g.Valid I ambient)
    (updates : ∀ i < (s.commands L).length, Update I P (tables i))
    (start : C L m (u,v)) (merge : Merge signal (s.commands L) os es) :
    (execute P g loans m (es.map label)).map (read P id) =
      (pair (s.playWith g L tables u) (run (settle loans) v os)).map (report (s.last L)) := by
  have law := execution base gate s updates start merge
  generalize execute P g loans m (es.map label) = a,
    pair (s.playWith g L tables u) (run (settle loans) v os) = b at *
  cases law with
  | none => rfl
  | both next => exact congrArg some (next.read_eq base)

/-- From the two private logs alone. This criterion needs no proposed
    interleaving, source history beyond the given cut. -/
theorem realize (base : Guarded word I P) (gate : g.Valid I ambient)
    (updates : ∀ i < (s.commands L).length, Update I P (tables i))
    (start : C L m (u,v)) (os : List Receipt) (h : Host) (o : Observation V × Clock W) :
    (∃ es, Merge signal (s.commands L) os es ∧
      (execute P g loans m (es.map label)).map (read P id) = some (o.1,o.2,h)) ↔
      s.releases = os.filterMap Sum.getRight? ∧
      (∃ y, s.playWith g L tables u = some y ∧ (s.last L).observe y = o) ∧
      run (settle loans) v os = some h := by
  constructor
  · rintro ⟨es,merge,ok⟩
    rw [exact base gate updates start merge] at ok
    refine ⟨by rw [← s.owner_word L]; exact (Independent.compatible ..).mp ⟨_,merge⟩,?_⟩
    simp only [pair,Option.map_bind,Option.map_map,Option.bind_eq_some_iff,
      Option.map_eq_some_iff,Function.comp_apply,report,Prod.mk.injEq] at ok
    obtain ⟨y,play,_,settled,l,r,rfl⟩ := ok
    exact ⟨⟨y,play,Prod.ext l r⟩,settled⟩
  · rintro ⟨releases,⟨y,play,eq⟩,settled⟩
    obtain ⟨es,merge⟩ := (Independent.compatible ..).mpr ((s.owner_word L).trans releases)
    exact ⟨es,merge,by rw [exact base gate updates start merge,play,settled]; simp [pair,report,eq]⟩

/-- Both successful executions recover a source run and the invariant
    at the *actual* final worker. It can continue without a relaunch. -/
theorem soundness (base : Guarded word I P) (gate : g.Valid I ambient)
    (updates : ∀ i < (s.commands L).length, Update I P (tables i))
    (start : C L m (u,v)) (merge : Merge signal (s.commands L) os es)
    (played : s.playWith g L tables u = some y) (settled : run (settle loans) v os = some h) :
    ∃ n, Run P g loans m (es.map label) n ∧ C (s.last L) n (y,h) ∧
      Safe I ambient slots loans initial Z n ∧ Frontier P g loans Z n ∧
      y.2.generation = m.time.generation + ((es.map label).map Label.spent).sum ∧
      y.2.credit + ((es.map label).map Label.spent).sum = m.time.credit ∧
      Installed.replay loans v ((es.map label).flatMap Label.events) = some h := by
  have law := execution base gate s updates start merge
  rw [played,settled] at law
  simp only [pair,Option.bind_some,Option.map_some] at law
  generalize ex : execute P g loans m (es.map label) = a at law
  cases law with
  | @both n _ next =>
    have r := (base.execute_iff gate start.safe).mp ex
    have same := next.read_eq base
    have time : n.time = y.2 := congrArg (fun z => z.2.1) same
    have last : n.host = h := congrArg (fun z => z.2.2) same
    have first : m.host = v := congrArg (fun z => z.2.2) (start.read_eq base)
    refine ⟨n,r,next,next.safe,next.safe.frontier,?_⟩
    rw [← time,← first,← last]
    exact r.account

/-- Launch at an ordinary typed caller, including one already parked at
    a reachable prefix. No paired typing or worker invariant is assumed. -/
theorem launch {t : Clock W} (base : Guarded word I P) (gate : g.Valid I ambient)
    (world : ambient t.world) (phys : Physical slots loans initial a h)
    (caller : Typed I Γ Z.effects a p Z.result Z.finish) (args : Assign Γ [] σ)
    (reached : execute P g loans ⟨.active (p.sub σ),t,h⟩ before = some m) :
    C L m (L.launch P m,m.host) :=
  .cached (.refl I P) (Joint.restart (Z := Z) base gate world phys caller args reached)
    (L.start P m)

/-- The source can select each body when it takes the step. The worker
    can have selected that body on its preceding command. Even different
    choices agree, as long as each is checked against the original. -/
theorem clients {t : Clock W} (base : Guarded word I P) (gate : g.Valid I ambient)
    (world : ambient t.world) (phys : Physical slots loans initial a h)
    (caller : Typed I Γ Z.effects a p Z.result Z.finish) (args : Assign Γ [] σ)
    (reached : execute P g loans ⟨.active (p.sub σ),t,h⟩ before = some m)
    (updates : ∀ i < (s.commands L).length, Update I P (tables i))
    (merge : Merge signal (s.commands L) os es) (edits : List (Program V × Label V W))
    (same : edits.map Prod.snd = es.map label)
    (valid : ∀ e ∈ edits, Update I P e.1) (last : Update I P Q) :
    (switching g loans m edits).map (read Q id) =
      (pair (s.playWith g L tables (L.launch P m)) (run (settle loans) m.host os)).map
        (report (s.last L)) := by
  rw [← Joint.clients base (Z := Z) gate world phys caller args reached edits Q valid last,same]
  exact exact base gate updates (launch (Z := Z) base gate world phys caller args reached) merge

end Koto.Kernel.Live
