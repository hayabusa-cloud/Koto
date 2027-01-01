import Proof.KernelLayout

/-! Change the representation of a running worker, even when the only
    remaining code is a cached instruction. The owner stays in place. -/
namespace Koto.Kernel.Layout
open Relational Sites

variable {V U X Y W : Type} (L : Layout V U) (M : Layout V X)

def decision : Decision U → Decision X
  | .done u => .done (L.convert M u)
  | .next p => .next (L.term M p)
  | .save o u ks => .save o (L.convert M u) (L.stack M ks)
  | .action a ks => .action a (L.stack M ks)
  | .invalid => .invalid

def migrate (worker : Worker U W) : Worker X W :=
  (match worker.1 with
   | .ready d => .ready (L.decision M d)
   | .parked o u ks => .parked o (L.convert M u) (L.stack M ks), worker.2)

inductive Workers (L : Layout V U) : Worker V W → Worker U W → Prop where
  | ready : Decisions L.relates a b → Workers L (.ready a,t) (.ready b,t)
  | parked : L.relates x y → Frames L.relates ks js →
      Workers L (.parked o x ks,t) (.parked o y js,t)

theorem change (h : L.Workers x y) : M.Workers x (L.migrate M y) := by
  cases h with
  | parked r f => exact .parked (L.converts M r) (L.frames M f)
  | ready d =>
    cases d with
    | done r => exact .ready (.done (L.converts M r))
    | next r => exact .ready (.next (L.terms M r))
    | save r f => exact .ready (.save (L.converts M r) (L.frames M f))
    | action f => exact .ready (.action (L.frames M f))
    | invalid => exact .ready .invalid

def command : Command U W → Command V W
  | .tick => .tick
  | .save => .save
  | .resume n w v => .resume n w (L.decode v)
  | .poll a r => .poll a r

theorem signal_eq (a : Command U W) : signal (L.command a) = signal a := by
  cases a <;> rfl

variable (P : Program V) (g : Gate V W)

theorem dispatch (r : L.Workers x y) (a : Command U W) :
    Match L.Workers (Sites.step P g x (L.command a))
      (Sites.step (L.program P) (L.gate g) y a) := by
  cases r with
  | @parked _ _ _ _ _ t param frames =>
    rcases t with ⟨world,ticket,credit⟩
    cases a with
    | resume n w v =>
      cases credit with
      | zero => exact .none
      | succ k =>
        simp [Sites.step,command,gate,show _ = _ from param,guard]
        split <;> rename_i h <;> simp [h]
        · exact .both (.ready (inspection (L.programs P)
            (frames.plug (.ret (.lit (show L.relates (L.decode v) v from rfl))))))
        · exact .none
    | _ => cases credit <;> exact .none
  | ready d =>
    cases d with
    | done | invalid => cases a <;> exact .none
    | next body =>
      cases a with
      | tick => exact .both (.ready (inspection (L.programs P) body))
      | _ => exact .none
    | save arg frames =>
      cases a with
      | save => exact .both (.parked arg frames)
      | _ => exact .none
    | action frames =>
      cases a with
      | poll a reply =>
        simp [Sites.step,command,guard]
        split
        · split
          · exact .both (.ready (inspection (L.programs P)
              (frames.plug (.ret (.lit ((L.programs P).reply a reply.value))))))
          · exact .both (.ready (.action frames))
        · exact .none
      | _ => exact .none

/- The intermediate carrier is existential at each move. Callers can
   choose the next representation without planning a chain of coercions. -/
inductive Schedule (V W : Type) : Type → Type → Type 1 where
  | done {U : Type} : Schedule V W U U
  | issue {U Y : Type} : Command U W → Schedule V W U Y → Schedule V W U Y
  | move {U X Y : Type} : Layout V X → Schedule V W X Y → Schedule V W U Y

namespace Schedule

def last {U Y : Type} : Schedule V W U Y → Layout V U → Layout V Y
  | .done, l => l
  | .issue _ rest, l => rest.last l
  | .move m rest, _ => rest.last m

def commands {U Y : Type} : Schedule V W U Y → Layout V U → List (Command V W)
  | .done, _ => []
  | .issue a rest, l => l.command a :: rest.commands l
  | .move m rest, _ => rest.commands m

def releases {U Y : Type} : Schedule V W U Y → List Sequence.Resource
  | .done => []
  | .issue a rest => (signal a).toList ++ rest.releases
  | .move _ rest => rest.releases

theorem owner_word (s : Schedule V W U Y) :
    (s.commands L).filterMap signal = s.releases := by
  induction s with
  | done => rfl
  | move _ _ ih => exact ih _
  | issue a _ ih =>
    simp only [commands,List.filterMap_cons,signal_eq,ih,releases]
    cases signal a <;> rfl

/-- A worker command selects the program that prepares its successor.
    A change of layout alone does not fetch an instruction. -/
def playWith {U Y : Type} : Schedule V W U Y → Layout V U → (Nat → Program V) →
    Worker U W → Option (Worker Y W)
  | .done, _, _, u => some u
  | .issue a rest, l, tables, u =>
    (Sites.step (l.program (tables 0)) (l.gate g) u a).bind
      (rest.playWith l (fun i => tables (i+1)))
  | .move m rest, l, tables, u => rest.playWith m tables (l.migrate m u)

def play {U Y : Type} (s : Schedule V W U Y) (l : Layout V U) :=
  s.playWith g l (fun _ => P)

theorem simulation (s : Schedule V W U Y) (h : L.Workers x y) :
    Match (s.last L).Workers (Independent.run (Sites.step P g) x (s.commands L))
      (s.play P g L y) := by
  induction s generalizing x with
  | done => exact .both h
  | move m _ ih => exact ih m (L.change m h)
  | issue a rest ih =>
    have r := L.dispatch P g h a
    simp only [play,playWith,commands,last,Independent.run]
    generalize Sites.step P g x (L.command a) = i, Sites.step (L.program P) (L.gate g) y a = j at *
    cases r with
    | none => exact .none
    | both r => exact ih L r

end Schedule

def launch (m : Node V W) : Worker U W :=
  (same V).migrate L (compile P m).1

private theorem reflectFrames (ks : Stack V) : Frames Eq ks ks := by
  induction ks with
  | nil => exact .nil
  | cons k _ ih =>
    cases k with
    | bind p => exact .bind (Relational.diagonal p) ih
    | handler => exact .handler ih

theorem start (m : Node V W) : L.Workers (compile P m).1 (L.launch P m) := by
  apply (same V).change
  rcases m with ⟨f,t,h⟩
  cases f with
  | active p => exact .ready (inspection (Programs.diagonal P) (Relational.diagonal p))
  | parked => exact .parked rfl (reflectFrames _)

def observe (u : Worker U W) : Observation V × Clock W :=
  (match u.1 with
   | .ready (.done v) => .returned (L.decode v)
   | .ready (.next _) => .computing
   | .ready (.save o v _) => .request o (L.decode v)
   | .ready (.action a _) => .offer a
   | .ready .invalid => .invalid
   | .parked o v _ => .suspended o (L.decode v), u.2)

private theorem agrees {x : Worker V W} (r : L.Workers x y) :
    (same V).observe x = L.observe y := by
  cases r with
  | parked h _ => simp [observe,same,show _ = _ from h]
  | ready d =>
    cases d with
    | done h | save h _ => simp [observe,same,show _ = _ from h]
    | _ => rfl

theorem read_eq (m : Node V W) (r : L.Workers (compile P m).1 y) :
    read P id m = ((L.observe y).1,(L.observe y).2,m.host) := by
  rw [← L.agrees r]
  rcases m with ⟨f,t,h⟩
  cases f with
  | parked => rfl
  | active p => cases e : inspect P p <;> simp [Relational.read,compile,observe,same,e]

open Independent (Merge run)

variable (s : Schedule V W U Y) {loans : Lifetime.Loans}

/-- The placement and number of layout changes are unrestricted. For
    every interleaving with the same releases, the two independent sites
    succeed exactly when the original evaluator accepts the entire word. -/
theorem exact (merge : Merge signal (s.commands L) os es) (m : Node V W) :
    (execute P g loans m (es.map label)).map (read P id) =
      (s.play P g L (L.launch P m)).bind fun y =>
        (run (settle loans) m.host os).map fun h =>
          (((s.last L).observe y).1,((s.last L).observe y).2,h) := by
  have eq := s.simulation L P g (L.start P m)
  have cut := exact_cut (P := P) (g := g) (loans := loans) merge m
  generalize ex : execute P g loans m (es.map label) = a,
    ef : run (Sites.step P g) (compile P m).1 (s.commands L) = b,
    et : s.play P g L (L.launch P m) = c at *
  cases eq with
  | none =>
    cases a with
    | none => rfl
    | some n => exact nomatch ((cut (compile P n).1 n.host).mp ⟨n,rfl,rfl⟩).1
  | @both u v r =>
    cases a with
    | none =>
      cases own : run (settle loans) m.host os with
      | none => rfl
      | some h => obtain ⟨_,bad,_⟩ := (cut u h).mpr ⟨rfl,own⟩; contradiction
    | some n =>
      obtain ⟨a,b⟩ := (cut (compile P n).1 n.host).mp ⟨n,rfl,rfl⟩
      cases Option.some.inj a
      rw [b]
      exact congrArg some ((s.last L).read_eq P n r)

theorem safe {I : Interface V} (checked : Guarded word I P) (gate : g.Valid I world)
    (ok : Safe I world slots loans initial Z m) (merge : Merge signal (s.commands L) os es)
    (played : s.play P g L (L.launch P m) = some y)
    (settled : run (settle loans) m.host os = some h) :
    ∃ n, Run P g loans m (es.map label) n ∧ Safe I world slots loans initial Z n ∧
      Frontier P g loans Z n ∧
      read P id n = (((s.last L).observe y).1,((s.last L).observe y).2,h) := by
  have same := L.exact P g s (loans := loans) merge m
  rw [played,settled] at same
  obtain ⟨n,e,readout⟩ := Option.map_eq_some_iff.mp same
  have r := (checked.execute_iff gate ok).mp e
  have endSafe := r.preserves_guarded checked gate ok
  exact ⟨n,r,endSafe,endSafe.frontier,readout⟩

/-- Local logs suffice. The owner needs the ordered word of committed
    releases, independent of every private layout, including intermediate
    layouts that do not appear in the final machine. -/
theorem realize (m : Node V W) (os : List Receipt) (h : Installed.Host)
    (out : Observation V × Clock W) :
    (∃ es, Merge signal (s.commands L) os es ∧
      (execute P g loans m (es.map label)).map (read P id) = some (out.1,out.2,h)) ↔
    s.releases = os.filterMap Sum.getRight? ∧
    (∃ y, s.play P g L (L.launch P m) = some y ∧ (s.last L).observe y = out) ∧
    run (settle loans) m.host os = some h := by
  constructor
  · rintro ⟨es,merge,result⟩
    rw [L.exact P g s merge] at result
    refine ⟨by rw [← s.owner_word L]; exact (Independent.compatible ..).mp ⟨es,merge⟩,?_⟩
    obtain ⟨y,play,eq⟩ := Option.bind_eq_some_iff.mp result
    obtain ⟨z,settle,pair⟩ := Option.map_eq_some_iff.mp eq
    obtain ⟨l,r,rfl⟩ := (Prod.mk.inj pair).imp_right Prod.mk.inj
    exact ⟨⟨y,play,Prod.ext l r⟩,settle⟩
  · rintro ⟨releases,⟨y,play,eq⟩,settled⟩
    obtain ⟨es,merge⟩ := (Independent.compatible ..).mpr ((s.owner_word L).trans releases)
    exact ⟨es,merge,by rw [L.exact P g s merge,play,settled]; simp [eq]⟩

/-- Exact charges at the owner and ticket boundary for the installed
    worker. Conversion itself makes no call to the owner. -/
theorem account {I : Interface V} (checked : Guarded word I P) (gate : g.Valid I world)
    (ok : Safe I world slots loans initial Z m) (merge : Merge signal (s.commands L) os es)
    (played : s.play P g L (L.launch P m) = some y)
    (settled : run (settle loans) m.host os = some h) :
    let ls := es.map label
    y.2.generation = m.time.generation + (ls.map Label.spent).sum ∧
    y.2.credit + (ls.map Label.spent).sum = m.time.credit ∧
    Installed.replay loans m.host (ls.flatMap Label.events) = some h := by
  obtain ⟨n,r,_,_,eq⟩ := L.safe P g s checked gate ok merge played settled
  have time : n.time = y.2 := congrArg (fun z => z.2.1) eq
  have host : n.host = h := congrArg (fun z => z.2.2) eq
  rw [← time,← host]
  exact r.account

end Koto.Kernel.Layout
