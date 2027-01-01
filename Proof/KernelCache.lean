import Proof.KernelClients
import Proof.KernelMigration

/-! A command consumes the instruction prepared before it. The table
    selected on this command prepares the next instruction. Owner-only
    events and layout moves consume no method table. -/
namespace Koto.Kernel.Live
open Installed (Host)
open Independent (Merge run)
open Sites (Worker Command Input compile signal label settle)
open Relational (Match Observation)

variable {V U Y W : Type} {P Q : Program V} {g : Gate V W}
  {loans : Lifetime.Loans} {L : Layout V U} {tables : Nat → Program V}

/-- Pair the independent results. Agreement on shared releases is
    checked separately by the merge, or by equality of release words. -/
def pair (worker : Option (Worker U W)) (owner : Option Host) :=
  worker.bind fun u => owner.map fun h => (u,h)

def report (L : Layout V U) (y : Worker U W × Host) : Observation V × Clock W × Host :=
  ((L.observe y.1).1,(L.observe y.1).2,y.2)

private def encode (L : Layout V U) : Command V W → Command U W
  | .resume n w v => .resume n w (L.encode v)
  | .save => .save
  | .tick => .tick
  | .poll a r => .poll a r

/-- Submit a decoded word in any initial layout. -/
def issue (L : Layout V U) : List (Command V W) → Layout.Schedule V W U U
  | [] => .done
  | c :: cs => .issue (encode L c) (issue L cs)

theorem issue_commands (L : Layout V U) (cs : List (Command V W)) :
    (issue L cs).commands L = cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    cases c <;> simp [issue,Layout.Schedule.commands,encode,Layout.command,L.roundtrip,ih]

namespace Cache

def delayed (P : Program V) (tables : Nat → Program V) :
    List (Input V W) → List (Program V × Label V W)
  | [] => []
  | .inr e :: es => (P,.io (.host e)) :: delayed P tables es
  | .inl c :: es => (P,label (.inl c)) :: delayed (tables 0) (fun i => tables (i+1)) es

def last (P : Program V) (tables : Nat → Program V) : Nat → Program V
  | 0 => P
  | i+1 => tables i

private theorem shift (P : Program V) (tables : Nat → Program V) (k : Nat) :
    last P tables (k+1) = last (tables 0) (fun i => tables (i+1)) k := by
  cases k <;> rfl

theorem labels (P : Program V) (tables : Nat → Program V) (es : List (Input V W)) :
    (delayed P tables es).map Prod.snd = es.map label := by
  induction es generalizing P tables with
  | nil => rfl
  | cons e _ ih => cases e <;> exact congrArg (List.cons _) (ih _ _)

theorem selected {F : Program V → Prop} {cs : List (Command V W)}
    (merge : Merge signal cs os es) (first : F P)
    (updates : ∀ i < cs.length, F (tables i)) :
    (∀ e ∈ delayed P tables es, F e.1) ∧ F (last P tables cs.length) := by
  induction merge generalizing P tables with
  | nil => exact ⟨by simp [delayed],first⟩
  | owner _ ih =>
    obtain ⟨tail,endOk⟩ := ih first updates
    exact ⟨by simp only [delayed,List.forall_mem_cons]; exact ⟨first,tail⟩,endOk⟩
  | worker _ _ ih | joint _ _ ih =>
    obtain ⟨tail,endOk⟩ := ih (tables := fun i => tables (i+1))
      (updates 0 (Nat.zero_lt_succ _)) (fun i h => updates (i+1) (Nat.succ_lt_succ h))
    refine ⟨by simp only [delayed,List.forall_mem_cons]; exact ⟨first,tail⟩,?_⟩
    rw [List.length_cons,shift]
    exact endOk

inductive Loaded (L : Layout V U) (P : Program V) :
    Node V W → Worker U W × Host → Prop where
  | ready {m : Node V W} : L.Workers (compile P m).1 u → Loaded L P m (u,m.host)

theorem Loaded.report_eq (h : Loaded L P m y) : Relational.read P id m = report L y := by
  cases h with
  | ready cache => exact L.read_eq _ _ cache

private theorem owner (h : Loaded L P m (u,v)) (e : Lifetime.Event) :
    Match (Loaded L P) (advance P g loans m (.io (.host e)))
      (pair (some u) (settle loans v (.inl e))) := by
  cases h with
  | ready cache =>
    obtain ⟨f,t,h⟩ := m
    cases obs : Installed.observe loans h (.host e) with
    | none => simp [advance,pair,settle,obs]; exact .none
    | some => simp [advance,pair,settle,obs]; exact .both (.ready cache)

private theorem command (reply : Q.reply = P.reply) (h : Loaded L P m (u,v)) (c : Command U W) :
    Match (Loaded L Q) (advance P g loans m (label (.inl (L.command c))))
      (pair (Sites.step (L.program Q) (L.gate g) u c)
        (run (settle loans) v ((signal (L.command c)).map Sum.inr).toList)) := by
  cases h with
  | ready cache =>
    have link := Sites.command_cut (g := g) (loans := loans) reply m (L.command c)
    have localStep := L.dispatch Q g cache c
    generalize advance P g loans m (label (.inl (L.command c))) = a,
      Sites.step Q g (compile P m).1 (L.command c) = i,
      Sites.step (L.program Q) (L.gate g) u c = j at *
    cases a with
    | none =>
      cases localStep with
      | none => exact .none
      | @both x y _ =>
        cases obs : run (settle loans) m.host ((signal (L.command c)).map Sum.inr).toList with
        | none => exact .none
        | some z => obtain ⟨_,bad,_⟩ := (link x z).mpr ⟨rfl,obs⟩; contradiction
    | some y =>
      obtain ⟨ran,obs⟩ := (link (compile Q y).1 y.host).mp ⟨y,rfl,rfl⟩
      subst i
      cases localStep with
      | both r => rw [obs]; exact .both (.ready r)

private theorem sequence {R : Node V W → Worker U W × Host → Prop}
    {S : Node V W → Worker Y W × Host → Prop}
    {x : Option (Node V W)} {y : Option (Worker U W)}
    {z : Option Host} {f : Node V W → Option (Node V W)} {j : Worker U W → Option (Worker Y W)}
    {k : Host → Option Host} (step : Match R x (pair y z))
    (rest : ∀ m u v, R m (u,v) → Match S (f m) (pair (j u) (k v))) :
    Match S (x.bind f) (pair (y.bind j) (z.bind k)) := by
  cases y <;> cases z <;> simp [pair] at step ⊢ <;> cases step
  · exact .none
  · exact .none
  · exact .none
  · rename_i h
    exact rest _ _ _ h

/-- The precise delay holds before any typing or equivalence assumption.
    Only replies need a common meaning across the prepared instructions. -/
theorem execution (s : Layout.Schedule V W U Y)
    (updates : ∀ i < (s.commands L).length, (tables i).reply = P.reply)
    (start : Loaded L P m (u,v)) (merge : Merge signal (s.commands L) os es) :
    Match (Loaded (s.last L) (last P tables (s.commands L).length))
      (switching g loans m (delayed P tables es))
      (pair (s.playWith g L tables u) (run (settle loans) v os)) := by
  induction s generalizing P m v os es tables with
  | move M _ ih =>
    cases start with
    | ready cache => exact ih updates (.ready (L.change M cache)) merge
  | done =>
    simp only [Layout.Schedule.commands] at merge
    induction es generalizing os m u v with
    | nil => cases merge; exact .both start
    | cons e es ih =>
      cases merge with
      | owner tail =>
        simp only [delayed,switching,run]
        exact sequence (j := some) (owner start _) (fun _ _ _ h => ih h tail)
  | issue a s ih =>
    simp only [Layout.Schedule.commands] at merge
    induction es generalizing os m u v with
    | nil => cases merge
    | cons e es jh =>
      cases merge with
      | owner tail =>
        simp only [delayed,switching,run]
        exact sequence (j := (Layout.Schedule.issue a s).playWith g L tables)
          (owner start _) (fun _ _ _ h => jh h tail)
      | worker release tail | joint release tail =>
        have first := command (g := g) (loans := loans) (updates 0 (Nat.zero_lt_succ _)) start a
        simp [release,run] at first
        simp only [delayed,switching,Layout.Schedule.last,Layout.Schedule.playWith,
          Layout.Schedule.commands,List.length_cons,shift,run]
        exact sequence first fun _ _ _ h =>
          ih (tables := fun i => tables (i+1)) (fun i bound =>
            (updates (i+1) (Nat.succ_lt_succ bound)).trans
              (updates 0 (Nat.zero_lt_succ _)).symm) h tail

end Cache
end Koto.Kernel.Live
