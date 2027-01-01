import Proof.RoleExecution
import Proof.RoleFIFO

/-! A recorded prefix can be compared with a network projection using
    just its length and its incoming bits. The ownership and retry checks
    still use the full local recording. -/
namespace Koto.Role.Execution
open BranchExecution (Event)
open EndpointTarget (table row)

abbrev Wire := List (Nat × Option Bool)

private def answer (tag : Nat) (bit : Bool) : Option Bool :=
  if tag = 7 then some bit else none

/-- Keep every committed tag and every received bit. A noncommitting
    reply never selects an edge, even when it carries a placeholder. -/
def wire (xs : List (Poll × Nat)) : Wire :=
  xs.filterMap fun (q,t) => if q.commit then some (t,answer t q.bit) else none

def history (events : List Event) : Wire := wire ((polls events).zip (offers events))

def incoming (xs : Wire) := xs.filterMap Prod.snd

private inductive Walk (g : Branch.Code) : Nat → Wire → Nat → Prop where
  | stop : Walk g i [] i
  | step : target g ⟨true,b⟩ i = some (t,j) → Walk g j xs k →
      Walk g i ((t,answer t b) :: xs) k

variable {g : Branch.Code} {i j k : Nat} {xs ys : Wire}

private theorem walk {qs ops} (h : run (target g) i qs = some (ops,j)) :
    Walk g i (wire (qs.zip ops)) j := by
  induction qs generalizing i ops with
  | nil =>
    cases Option.some.inj h
    exact .stop
  | cons q qs ih =>
    obtain ⟨t,d,tail,act,rest,rfl⟩ := Live.run_cons h
    rcases q with ⟨c,b⟩
    cases c
    · obtain ⟨_,_,eq⟩ := Option.map_eq_some_iff.mp act
      cases (Prod.mk.inj eq).2
      exact ih rest
    · exact .step act (ih rest)

private theorem same_step {a b : Bool} {t u : Nat}
    (left : target g ⟨true,a⟩ i = some (t,j))
    (right : target g ⟨true,b⟩ i = some (u,k)) :
    t = u ∧ (answer t a = answer u b → j = k) := by
  obtain ⟨r,get,eq⟩ := Option.map_eq_some_iff.mp left
  rw [target,get,Option.map_some,Option.some.injEq] at right
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj right
  refine ⟨rfl,?_⟩
  rw [EndpointTarget.fetch] at get
  obtain ⟨instr,_,rfl⟩ := Option.map_eq_some_iff.mp get
  cases instr <;> simp [row,EndpointTarget.Row.next,answer,EndpointTarget.actionTag] <;>
    intro h <;> rw [h]

private theorem Walk.replay (h : Walk g i xs j) (ps : List Link.Port)
    (eq : xs = wire (ps.map FIFO.signal)) :
    run (target g) i ((ps.map FIFO.signal).map Prod.fst) =
      some ((ps.map FIFO.signal).map Prod.snd,j) := by
  induction ps generalizing i xs with
  | nil =>
    change xs = [] at eq
    subst xs
    cases h
    rfl
  | cons p ps ih =>
    change xs = ((FIFO.signal p).2,answer (FIFO.signal p).2 (FIFO.signal p).1.bit) ::
      wire (ps.map FIFO.signal) at eq
    cases h with
    | stop => contradiction
    | @step b _ t d tail _ act rest =>
      obtain ⟨pair,suffix⟩ := List.cons.inj eq
      obtain ⟨r,get,_⟩ := Option.map_eq_some_iff.mp act
      have other : target g (FIFO.signal p).1 i =
          some (r.offer,r.next i true (FIFO.signal p).1.bit) := by
        rw [target,get]; rfl
      obtain ⟨tags,agree⟩ := same_step act other
      obtain ⟨tag,bit⟩ := Prod.mk.inj pair
      have dst := agree (by rw [← tags,tag]; exact tag ▸ bit)
      have step : target g (FIFO.signal p).1 i = some ((FIFO.signal p).2,d) := by
        rw [other,← tags,tag,← dst]
      simp [run,step,ih rest suffix,-List.map_map]

/-- Erasing pending polls and owner events recovers the very same program
    address. The ledger itself is still computed from the unabridged report. -/
theorem replay_committed {slots events} (ps : List Link.Port)
    (driver : Installed.drive (table g) slots i events = some j)
    (eq : history events = wire (ps.map FIFO.signal)) :
    run (target g) i ((ps.map FIFO.signal).map Prod.fst) =
      some ((ps.map FIFO.signal).map Prod.snd,j) :=
  (walk (drive_iff.mp driver).2).replay ps eq

private theorem Walk.prefix (left : Walk g i xs j) (right : Walk g i ys k)
    (bound : xs.length ≤ ys.length) (bits : (incoming xs).IsPrefix (incoming ys)) :
    xs.IsPrefix ys := by
  induction left generalizing ys with
  | stop => exact List.nil_prefix
  | @step a pc t next rest last act _ ih =>
    cases right with
    | stop => simp at bound
    | @step b _ u d tail _ other more =>
      obtain ⟨rfl,agree⟩ := same_step act other
      have pair : answer t a = answer t b ∧ (incoming rest).IsPrefix (incoming tail) := by
        by_cases test : t = 7 <;> simpa [incoming,answer,test] using bits
      cases agree pair.1
      exact List.cons_prefix_cons.mpr ⟨by rw [pair.1],ih more (by simpa using bound) pair.2⟩

/-- A local comparison to one schedule. This does not assert that
    several independently chosen cuts form a consistent global cut. -/
def Criterion (events : List Event) (schedule : List (Poll × Nat)) : Prop :=
  (history events).IsPrefix (wire schedule) ↔
    (history events).length ≤ (wire schedule).length ∧
    (incoming (history events)).IsPrefix (incoming (wire schedule))

variable {s : Spec} {es : Entries} {slots : Installed.Slots} {loans : Lifetime.Loans}
  {events : List Event} {h : Installed.Host}

theorem Result.prefix_iff (res : Result s g es slots loans events j h)
    (ok : check s g es = true) {word : List (Poll × Nat)}
    (schedule : run (target g) 0 (word.map Prod.fst) = some (word.map Prod.snd,k)) :
    Criterion events word := by
  obtain ⟨⟨_,src,_⟩,_⟩ := res
  obtain ⟨_,_,_,model,actual,_⟩ := preserves ok (polls events)
  cases Option.some.inj (model.symm.trans src)
  have linked := walk schedule
  rw [← List.zip_of_prod (xs := word) rfl rfl] at linked
  exact ⟨fun h => ⟨h.length_le,h.filterMap Prod.snd⟩,fun h => (walk actual).prefix linked h.1 h.2⟩

theorem Result.rendezvous (res : Result s g es slots loans events j h)
    (ok : check s g es = true) {net : List Network.Member} {schedule : List Network.Round}
    {final : Network.Positions} (linked : Network.execute net (Network.initial net) schedule = some final)
    (member : net[i]?.map Network.Member.code = some g) :
    Criterion events (Network.project i schedule) := by
  obtain ⟨m,hit,rfl⟩ := Option.map_eq_some_iff.mp member
  have idx := (List.getElem?_eq_some_iff.mp hit).choose
  obtain ⟨_,_,run⟩ := Network.projected linked hit
    (show (Network.initial net)[i]? = some 0 by simp [Network.initial,idx])
  exact res.prefix_iff ok run

theorem Result.fifo {n : Nat} {team : Fin n → FIFO.Member} {c turns} (i : Fin n)
    (res : Result (team i).spec (team i).code (team i).entries slots loans events j h)
    (ok : FIFO.Checked (team i)) (linked : FIFO.Trace c team Link.Buffered.empty (fun _ => 0) turns) :
    Criterion events (FIFO.project i turns) := by
  obtain ⟨_,run⟩ := linked.2.2.2 i
  exact res.prefix_iff ok.1 run

end Koto.Role.Execution
