import Proof.Audit

/-! A first-order interpreter with the innermost frame at the head.
    Calls and returns do not rebuild the whole enclosing program. -/
namespace Koto.Examples.Trampoline
open Kernel

variable {V W : Type}

structure Cursor (V : Type) where
  head : Term V
  frames : Stack V

def wrap : Frame V → Term V → Term V
  | .bind q, p => .bind p q
  | .handler h, p => .handle h p

def unwind : Stack V → Term V → Term V
  | [], p => p
  | f :: fs, p => unwind fs (wrap f p)

def load : Term V → Stack V → Cursor V
  | .bind p q, fs => load p (.bind q :: fs)
  | .handle h p, fs => load p (.handler h :: fs)
  | p, fs => ⟨p,fs⟩

def reflect (c : Cursor V) := unwind c.frames c.head

def canonical (c : Cursor V) : Prop :=
  match c.head with
  | .bind .. | .handle .. => False
  | _ => True

theorem normalized (p : Term V) (fs : Stack V) : canonical (load p fs) := by
  induction p generalizing fs with
  | bind _ _ ih _ | handle _ _ ih => exact ih _
  | _ => trivial

theorem reflect_load (p : Term V) (fs : Stack V) : reflect (load p fs) = unwind fs p := by
  induction p generalizing fs with
  | bind _ _ ih _ | handle _ _ ih => rw [load,ih]; rfl
  | _ => rfl

theorem load_unwind (p : Term V) (fs gs : Stack V) :
    load (unwind fs p) gs = load p (fs ++ gs) := by
  induction fs generalizing p with
  | nil => rfl
  | cons f fs ih => cases f <;> rw [unwind,ih] <;> rfl

theorem load_reflect (c : Cursor V) (ok : canonical c) : load (reflect c) [] = c := by
  rcases c with ⟨p,fs⟩
  unfold reflect
  rw [load_unwind,List.append_nil]
  cases p <;> first | rfl | contradiction

theorem unwind_plug (fs ks : Stack V) (p : Term V) :
    unwind fs (plug ks p) = plug (fs.reverse ++ ks) p := by
  induction fs generalizing ks with
  | nil => rfl
  | cons f fs ih =>
    rw [unwind,List.reverse_cons,List.append_assoc,List.singleton_append,← ih]
    cases f <;> rfl

inductive View (V : Type) where
  | done (v : V)
  | next (c : Cursor V)
  | save (op : Op) (v : V) (ks : Stack V)
  | action (a : Sequence.Action) (ks : Stack V)
  | invalid

def View.read : View V → Decision V
  | .next c => .next (reflect c)
  | .done v => .done v
  | .save o v ks => .save o v ks
  | .action a ks => .action a ks
  | .invalid => .invalid

/-- Stop the search at the first matching delimiter. A shallow
    continuation omits the delimiter. A deep one reinstalls it. -/
def drive (P : Program V) : Stack V → Decision V → View V
  | _, .invalid => .invalid
  | fs, .next p => .next (load p fs)
  | fs, .action a ks => .action a (fs.reverse ++ ks)
  | [], .done v => .done v
  | .bind q :: fs, .done v => .next (load (q.sub (single v)) fs)
  | .handler h :: fs, .done v => .next (load ((P.handler h).onReturn.sub (single v)) fs)
  | [], .save o v ks => .save o v ks
  | .bind q :: fs, .save o v ks => drive P fs (.save o v (.bind q :: ks))
  | .handler h :: fs, .save o v ks => match (P.handler h).lookup o with
    | none => drive P fs (.save o v (.handler h :: ks))
    | some (m,c) => .next (load ((c.sub (single v)).fill (capture m h ks)) fs)

def step (P : Program V) (c : Cursor V) := drive P c.frames (inspect P c.head)

theorem one_frame (P : Program V) (p : Term V) (f : Frame V) (fs : Stack V) :
    drive P (f :: fs) (inspect P p) = drive P fs (inspect P (wrap f p)) := by
  cases f with
  | bind q =>
    simp only [wrap,inspect]
    cases inspect P p <;> simp [drive,load]
  | handler h =>
    simp only [wrap,inspect]
    cases inspect P p <;> simp [drive,load]
    split <;> rename_i eq <;> simp [eq,drive]

theorem step_reflect (P : Program V) (c : Cursor V) :
    (step P c).read = inspect P (reflect c) := by
  rcases c with ⟨p,fs⟩
  change (drive P fs (inspect P p)).read = inspect P (unwind fs p)
  induction fs generalizing p with
  | nil =>
    simp only [unwind]
    cases inspect P p <;> simp [drive,View.read,reflect_load,unwind]
  | cons f fs ih => rw [one_frame,ih,unwind]

theorem step_load (P : Program V) (p : Term V) : (step P (load p [])).read = inspect P p := by
  rw [step_reflect,reflect_load]; rfl

theorem restore (ks : Stack V) (v : V) :
    reflect (load (.ret (.lit v)) ks.reverse) = plug ks (.ret (.lit v)) := by
  rw [reflect_load]
  simpa [plug] using unwind_plug ks.reverse [] (.ret (.lit v))

inductive Control (V : Type) where
  | running (c : Cursor V)
  | parked (op : Op) (v : V) (ks : Stack V)

def Control.read : Control V → Focus V
  | .running c => .active (reflect c)
  | .parked o a ks => .parked o a ks

structure Machine (V W : Type) where
  control : Control V
  clock : Clock W
  host : Installed.Host

def lower : Node V W → Machine V W
  | ⟨.active p,t,h⟩ => ⟨.running (load p []),t,h⟩
  | ⟨.parked o v ks,t,h⟩ => ⟨.parked o v ks,t,h⟩

def read (m : Machine V W) : Node V W := ⟨m.control.read,m.clock,m.host⟩

theorem read_lower (m : Node V W) : read (lower m) = m := by
  rcases m with ⟨(_|_),_,_⟩ <;> simp [lower,read,Control.read,reflect_load,unwind]

def advance (P : Program V) (g : Gate V W) (loans : Lifetime.Loans) :
    Machine V W → Label V W → Option (Machine V W)
  | ⟨f,t,h⟩, .io (.host e) => (Installed.observe loans h (.host e)).map fun j => ⟨f,t,j⟩
  | ⟨.running c,t,h⟩, .io (.poll a r) => do
    let .action b ks := step P c | none
    guard (a = b)
    let j ← Installed.observe loans h (.poll a r)
    let target := if r.observation.control = .ok then
      load (.ret (.lit (P.reply a r.value))) ks.reverse else c
    return ⟨.running target,t,j⟩
  | ⟨.running c,t,h⟩, .silent => do
    let .next dst := step P c | none
    return ⟨.running dst,t,h⟩
  | ⟨.running c,t,h⟩, .save => do
    let .save o a ks := step P c | none
    return ⟨.parked o a ks,t,h⟩
  | ⟨.parked o a ks,⟨w,n,k+1⟩,h⟩, .resume token u v => do
    guard (n = token ∧ g.extendsTo w u ∧ g.permits u o a v)
    return ⟨.running (load (.ret (.lit v)) ks.reverse),⟨u,n+1,k⟩,h⟩
  | _, _ => none

variable {P : Program V} {g : Gate V W} {loans : Lifetime.Loans}

theorem commutes (m : Machine V W) (l : Label V W) :
    (advance P g loans m l).map read = Kernel.advance P g loans (read m) l := by
  rcases m with ⟨f,t,h⟩
  cases l with
  | silent | save =>
    cases f with
    | parked => rfl
    | running c =>
      simp only [read,Control.read,advance,Kernel.advance,← step_reflect]
      cases step P c <;> rfl
  | io event =>
    cases event with
    | host e =>
      simp only [read,advance,Kernel.advance]
      cases Installed.observe loans h (.host e) <;> rfl
    | poll a r =>
      cases f with
      | parked => rfl
      | running c =>
        simp only [read,Control.read,advance,Kernel.advance,← step_reflect]
        cases step P c <;> try rfl
        case action b ks =>
          by_cases eq : a = b
          · subst b
            cases Installed.observe loans h (.poll a r) with
            | none => simp [guard,View.read]
            | some j =>
              simp [guard,View.read,read,Control.read,deliver]
              split <;> simp [restore]
          · simp [guard,View.read,eq]; rfl
  | resume token u v =>
    cases f with
    | running => rfl
    | parked o a ks =>
      rcases t with ⟨w,n,_|k⟩
      · rfl
      simp only [read,Control.read,advance,Kernel.advance,guard]
      split
      · simp [Option.bind,read,Control.read,restore]
      · rfl

def execute (P : Program V) (g : Gate V W) (loans : Lifetime.Loans) :
    Machine V W → List (Label V W) → Option (Machine V W)
  | m, [] => some m
  | m, e :: es => (advance P g loans m e).bind fun n => execute P g loans n es

theorem steps (m : Machine V W) (ls : List (Label V W)) :
    (execute P g loans m ls).map read = Kernel.execute P g loans (read m) ls := by
  induction ls generalizing m with
  | nil => rfl
  | cons l ls ih =>
    rw [execute,Kernel.execute,← commutes]
    cases advance P g loans m l with
    | none => rfl
    | some n => exact ih n

theorem exact_execution (m : Node V W) (ls : List (Label V W)) :
    (execute P g loans (lower m) ls).map read = Kernel.execute P g loans m ls := by
  rw [steps,read_lower]

/-- A cursor can be lowered once and run for an arbitrary finite prefix,
    including across open requests. Rejection is preserved in both directions. -/
theorem represents {I : Interface V} {ambient : W → Prop}
    (checked : Checked I P) (gate : g.Valid I ambient)
    (start : Safe I ambient slots loans initial Z m) :
    (∃ c, execute P g loans (lower m) ls = some c ∧ read c = n) ↔ Run P g loans m ls n := by
  rw [← Option.map_eq_some_iff,exact_execution,execute_iff checked gate start]

theorem preservation {I : Interface V} {ambient : W → Prop}
    (checked : Checked I P) (gate : g.Valid I ambient)
    (start : Safe I ambient slots loans initial Z m)
    (run : execute P g loans (lower m) ls = some c) :
    Safe I ambient slots loans initial Z (read c) ∧ Frontier P g loans Z (read c) ∧
    Installed.replay loans m.host (ls.flatMap Label.events) = some c.host := by
  have source := (represents checked gate start).mp ⟨c,run,rfl⟩
  have post := source.preserves checked gate start
  exact ⟨post,post.frontier,source.account.2.2⟩

theorem completed {I : Interface V} {ambient : W → Prop}
    (checked : Checked I P) (gate : g.Valid I ambient)
    (start : Safe I ambient slots loans initial Z m)
    (run : execute P g loans (lower m) ls = some ⟨.running c,time,h⟩)
    (returned : step P c = .done v) :
    Z.result v ∧ h.held = Z.finish.owned ∧ Physical slots loans initial Z.finish h := by
  obtain ⟨_,s,host,atHead⟩ := (preservation checked gate start run).1
  change Typed I [] Z.effects s (reflect c) Z.result Z.finish at atHead
  have obs : inspect P (reflect c) = .done v := by rw [← step_reflect,returned]; rfl
  have desc := (inspect_exact atHead).mp obs
  generalize reflect c = p at desc atHead
  cases desc with
  | done value =>
    cases atHead with
    | ret typed => exact ⟨typed.read value,host.held,host⟩

theorem saved {I : Interface V} {ambient : W → Prop}
    (checked : Checked I P) (gate : g.Valid I ambient)
    (start : Safe I ambient slots loans initial Z m)
    (run : execute P g loans (lower m) ls = some ⟨.parked o a ks,time,h⟩) :
    ∃ s, Physical slots loans initial s h ∧ Z.effects o s ∧ I.input o a ∧
      Typed I [I.answer o] Z.effects s (plug ks (.ret (.var 0))) Z.result Z.finish := by
  obtain ⟨_,s,host,arg,row,hole⟩ := (preservation checked gate start run).1
  exact ⟨s,host,row,arg,hole.formal⟩

#koto_audit normalized
#koto_audit reflect_load
#koto_audit load_reflect
#koto_audit step_reflect
#koto_audit commutes
#koto_audit exact_execution
#koto_audit represents
#koto_audit preservation
#koto_audit completed
#koto_audit saved
end Koto.Examples.Trampoline

namespace Koto.Examples.Trampoline
open Kernel
open Installed (observe replay)
open BranchExecution (Event)

variable {V W : Type} {P : Program V} {g : Gate V W} {loans : Lifetime.Loans}
  {c : Cursor V} {time : Clock W} {h j : Installed.Host} {a : Sequence.Action}
  {I : Interface V} {ambient : W → Prop} {Z : Port V}

def Pending (a : Sequence.Action) : Event → Prop
  | .host _ => True
  | .poll b r => b = a ∧ r.observation.control ≠ .ok

/-- Allow any interleaving of host progress and retries of this action.
    The equality also covers rejected prefixes and nonzero progress. -/
theorem pending (offered : step P c = .action a ks)
    (wait : ∀ e ∈ es, Pending a e) :
    execute P g loans ⟨.running c,time,h⟩ (es.map Label.io) =
      (replay loans h es).map (fun k => ⟨.running c,time,k⟩) := by
  induction es generalizing h with
  | nil => rfl
  | cons e es ih =>
    have rest (k : Installed.Host) := ih (h := k) (fun x mem => wait x (by simp [mem]))
    have head := wait e (by simp)
    cases e with
    | host event =>
      simp only [List.map_cons,execute,advance,replay]
      cases observe loans h (.host event) with
      | none => rfl
      | some k => exact rest k
    | poll b r =>
      obtain ⟨rfl,ne⟩ := head
      simpa [execute,advance,replay,offered,observe,ne,guard] using (rest h)

theorem offered (checked : Checked I P) (gate : g.Valid I ambient)
    (start : Safe I ambient slots loans initial Z m)
    (run : execute P g loans (lower m) ls = some ⟨.running c,time,h⟩)
    (seen : step P c = .action a ks) :
    ∃ s u, Physical slots loans initial s h ∧ a.advance s = some u ∧
      Hole I ks (I.reply a) u Z ∧
      ∀ b r, (advance P g loans ⟨.running c,time,h⟩ (.io (.poll b r))).isSome ↔
        b = a ∧ Installed.Permitted loans h.ledger a r := by
  obtain ⟨_,s,host,typed⟩ := (preservation checked gate start run).1
  change Physical slots loans initial s h at host
  change Typed I [] Z.effects s (reflect c) Z.result Z.finish at typed
  have obs : inspect P (reflect c) = .action a ks := by rw [← step_reflect,seen]; rfl
  have desc := (inspect_exact typed).mp obs
  generalize reflect c = p at desc typed
  cases desc with
  | action offer =>
    obtain ⟨u,valid,tail⟩ := offer.cut typed
    refine ⟨s,u,host,Sequence.Action.advance_iff.mpr valid,tail,?_⟩
    intro b r
    by_cases eq : b = a
    · subst b
      rw [← host.permitted valid r]
      simp [advance,seen,guard]
      cases observe loans h (.poll a r) <;> simp
    · simp [advance,seen,guard,eq]

theorem unchanged (now : Physical slots loans initial s h) (wait : ∀ e ∈ es, Pending a e)
    (host : replay loans h es = some j) : Physical slots loans initial s j := by
  induction es generalizing h with
  | nil => cases Option.some.inj host; exact now
  | cons e es ih =>
    obtain ⟨_,record,tail⟩ := Option.bind_eq_some_iff.mp host
    refine ih ?_ (fun x mem => wait x (by simp [mem])) tail
    cases e with
    | host => exact now.host record
    | poll b r =>
      obtain ⟨_,ne⟩ := wait (.poll b r) (by simp)
      simp [observe,ne] at record
      cases record; exact now

/-- The session and ownership transition is charged only at the commit.
    Reconstruct the tail from the cursor that survived every earlier poll.
    The ledger at the start of the wait may differ from the one that
    permits this action. -/
theorem commit (checked : Checked I P) (gate : g.Valid I ambient)
    (start : Safe I ambient slots loans initial Z m)
    (run : execute P g loans (lower m) ls = some ⟨.running c,time,h⟩)
    (seen : step P c = .action a ks) (wait : ∀ e ∈ es, Pending a e)
    (host : replay loans h es = some j)
    (ok : observe loans j (.poll a ⟨⟨count,.ok⟩,bit⟩) = some k) :
    let next := load (.ret (.lit (P.reply a bit))) ks.reverse
    execute P g loans ⟨.running c,time,h⟩ (es.map Label.io) = some ⟨.running c,time,j⟩ ∧
    advance P g loans ⟨.running c,time,j⟩ (.io (.poll a ⟨⟨count,.ok⟩,bit⟩)) =
      some ⟨.running next,time,k⟩ ∧
    ∃ s u, Physical slots loans initial s h ∧ Physical slots loans initial s j ∧
      a.advance s = some u ∧ Physical slots loans initial u k ∧
      Typed I [] Z.effects u (reflect next) Z.result Z.finish := by
  obtain ⟨s,u,physical,act,tail,_⟩ := offered checked gate start run seen
  have before := unchanged physical wait host
  refine ⟨by rw [pending seen wait,host]; rfl,by simp [advance,seen,guard,ok],
    s,u,physical,before,act,before.commit (Sequence.Action.advance_iff.mp act) ok,?_⟩
  rw [restore]
  exact tail [] _ (.lit (checked.reply a bit))

theorem plug_append (outer inner : Stack V) (p : Term V) :
    plug (outer ++ inner) p = plug outer (plug inner p) := by
  induction outer with
  | nil => rfl
  | cons f _ ih => cases f <;> simp only [List.cons_append,plug,ih]

/-- A forwarded question can cross a policy delimiter. Answering the
    question reinstates the delimiter between the same two stacks. -/
theorem reinstated (outer inner : Stack V) (d : Nat)
    (extendsWorld : g.extendsTo w u = true) (answer : g.permits u o a' v = true) :
    (advance P g loans ⟨.parked o a' (outer ++ .handler d :: inner),⟨w,n,i+1⟩,h⟩
        (.resume n u v)).map read =
      some ⟨.active (plug outer (.handle d (plug inner (.ret (.lit v))))),⟨u,n+1,i⟩,h⟩ := by
  rw [commutes]
  simp [Kernel.advance,guard,extendsWorld,answer,read,Control.read,plug_append,plug]

#koto_audit pending
#koto_audit offered
#koto_audit unchanged
#koto_audit commit
#koto_audit plug_append
#koto_audit reinstated

end Koto.Examples.Trampoline

/-! Lower a checked invariant transition to its preorder test. Only a
    monotone requirement already established at entry can be erased.
    The answer guard, generation check and credit check remain. -/
namespace Koto.Examples.World

open Kernel
open RequirementQuote (Value quote)
variable {D : Type} {F : D → Type} {i : D} {V : Type}

structure Invariant (F : D → Type) (i : D) where
  le : F i → F i → Bool
  refl : ∀ w, le w w = true
  trans : ∀ w u t, le w u = true → le u t = true → le w t = true
  req : Value F i
  typed : RequirementQuote.Typed .requirement req

def Invariant.holds (f : Invariant F i) (w : F i) :=
  RequirementQuote.run .requirement f.req w = some true

abbrev Answers (V W : Type) := W → Op → V → V → Bool

def full (f : Invariant F i) (test : Answers V (F i)) : Gate V (F i) :=
  ⟨fun w u => f.le w u && (RequirementQuote.run .expression (quote f.req) w == some true) &&
    (RequirementQuote.run .expression (quote f.req) u == some true), test⟩

def lower (f : Invariant F i) (test : Answers V (F i)) : Gate V (F i) := ⟨f.le,test⟩

variable {f : Invariant F i} {test : Answers V (F i)} {I : Interface V}
  {P : Program V} {m n : Node V (F i)} {loans : Lifetime.Loans}

def Invariant.Monotone (f : Invariant F i) :=
  ∀ w u, f.le w u = true → f.holds w → f.holds u

theorem valid (mono : f.Monotone)
    (answers : ∀ w o a v, f.holds w → I.input o a → test w o a v = true →
      I.answer o v) : (lower f test).Valid I f.holds :=
  ⟨fun w u ambient ext => mono w u ext ambient,answers⟩

/-- Quote the actual typed requirement at both ends of the transition. -/
theorem extension (mono : f.Monotone) (ok : f.holds w) (u : F i) :
    (full f test).extendsTo w u = f.le w u := by
  obtain ⟨_,p,h⟩ := RequirementQuote.quote_preserves f.typed
  have eq (x : F i) := (h x).2.trans (h x).1.symm
  have next := mono w u
  unfold Invariant.holds at *
  cases step : f.le w u with
  | false => simp [full,step]
  | true => simp [full,eq,step,ok,next step ok]

theorem same (mono : f.Monotone) (ok : f.holds m.time.world) (l : Label V (F i)) :
    advance P (full f test) loans m l = advance P (lower f test) loans m l := by
  rcases m with ⟨focus,⟨w,n,k⟩,h⟩
  change f.holds w at ok
  cases l with
  | io e => cases e <;> cases focus <;> rfl
  | resume =>
    cases focus <;> cases k <;> try rfl
    simp only [advance,extension mono ok]
    rfl
  | _ => cases focus <;> rfl

theorem advances (ok : advance P (lower f test) loans m l = some n) :
    f.le m.time.world n.time.world = true := by
  rcases m with ⟨focus,⟨w,j,k⟩,h⟩
  cases l with
  | io e =>
    cases e with
    | host =>
      obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp ok
      exact f.refl _
    | poll =>
      cases focus with
      | parked => contradiction
      | active p =>
        cases seen : inspect P p <;> simp [advance,seen,guard,Option.bind_eq_some_iff] at ok
        obtain ⟨_,_,_,rfl⟩ := ok
        exact f.refl _
  | silent | save =>
    cases focus with
    | parked => contradiction
    | active p =>
      cases seen : inspect P p <;> simp [advance,seen] at ok
      cases ok; exact f.refl _
  | resume =>
    cases focus <;> cases k <;> try contradiction
    simp [advance,guard,Option.bind_eq_some_iff] at ok
    obtain ⟨⟨_,ext,_⟩,rfl⟩ := ok
    exact ext

theorem erase (mono : f.Monotone) (ok : f.holds m.time.world) (ls : List (Label V (F i))) :
    execute P (full f test) loans m ls = execute P (lower f test) loans m ls := by
  induction ls generalizing m with
  | nil => rfl
  | cons l ls ih =>
    rw [execute,execute,same mono ok]
    cases tryStep : advance P (lower f test) loans m l with
    | none => rfl
    | some u => exact ih (mono _ _ (advances tryStep) ok)

/-- Necessity uses one parked request with an admissible answer and one
    credit. A particular endpoint might never see the bad transition. -/
theorem erase_iff (f : Invariant F i) (P : Program V) (v : V) (loans : Lifetime.Loans) :
    f.Monotone ↔ ∀ test (m : Node V (F i)), f.holds m.time.world → ∀ ls,
      execute P (full f test) loans m ls = execute P (lower f test) loans m ls := by
  constructor
  · exact fun mono _ _ ok => erase mono ok
  · intro eq w u le holds
    obtain ⟨_,p,h⟩ := RequirementQuote.quote_preserves f.typed
    have quoted (x : F i) := (h x).2.trans (h x).1.symm
    have check := eq (fun _ _ _ _ => true) ⟨.parked .blocked v [],⟨w,0,1⟩,⟨[],{}⟩⟩
      holds [.resume 0 u v]
    unfold Invariant.holds at *
    apply Classical.byContradiction
    intro fail
    simp [execute,advance,guard,failure,full,lower,quoted,holds,le,fail] at check

structure Relation (f : Invariant F i) (X : Type) where
  holds : F i → Nat → X → Prop
  mono : ∀ w u k x, f.le w u = true → holds w k x → holds u k x
  down : ∀ w k j x, j ≤ k → holds w k x → holds w j x

def later (r : Relation f X) : Relation f X where
  holds w k x := match k with
    | 0 => True
    | j+1 => r.holds w j x
  mono := by
    intro w u k x step old
    cases k with
    | zero => trivial
    | succ j => exact r.mono w u j x step old
  down := by
    intro w k j x le old
    cases j with
    | zero => trivial
    | succ j =>
      cases k with
      | zero => omega
      | succ k => exact r.down w k j x (by omega) old

theorem reaches (run : Run P (lower f test) loans m ls n) :
    f.le m.time.world n.time.world = true := by
  induction run with
  | nil => exact f.refl _
  | cons step _ ih =>
    cases step with
    | resume ext _ => exact f.trans _ _ _ ext ih
    | _ => exact ih

/-- An indexed read-only fact persists along the entire computation.
    For a delayed fact the first successful resume discharges the delay.
    Silent, host, retry and save steps cannot spend that credit. -/
theorem transport (r : Relation f X) (run : Run P (lower f test) loans m ls n) :
    (r.holds m.time.world m.time.credit x → r.holds n.time.world n.time.credit x) ∧
    ((later r).holds m.time.world m.time.credit x → m.time.generation < n.time.generation →
      r.holds n.time.world n.time.credit x) := by
  obtain ⟨gen,credit,_⟩ := run.account
  constructor
  · intro old
    exact r.down _ _ _ _ (by omega) (r.mono _ _ _ _ (reaches run) old)
  · intro delayed spent
    cases h : m.time.credit with
    | zero => omega
    | succ k =>
      rw [h] at delayed
      exact r.down _ k _ _ (by omega) (r.mono _ _ _ _ (reaches run) delayed)

theorem observe (mono : f.Monotone) (checked : Checked I P) (answers : (lower f test).Valid I f.holds)
    (ok : Safe I f.holds slots loans initial Z m)
    (ran : Trampoline.execute P (full f test) loans (Trampoline.lower m) ls = some c)
    (r : Relation f X) (delayed : (later r).holds m.time.world m.time.credit x)
    (spent : m.time.generation < c.clock.generation) :
    Safe I f.holds slots loans initial Z (Trampoline.read c) ∧
      r.holds c.clock.world c.clock.credit x := by
  have eq := Trampoline.exact_execution (P := P) (g := full f test) (loans := loans) m ls
  rw [ran,Option.map_some,erase mono ok.1] at eq
  have actual := (execute_iff checked answers ok).mp eq.symm
  exact ⟨actual.preserves checked answers ok,(transport r actual).2 delayed spent⟩

#koto_audit extension
#koto_audit valid
#koto_audit same
#koto_audit advances
#koto_audit erase
#koto_audit erase_iff
#koto_audit reaches
#koto_audit transport
#koto_audit observe

end Koto.Examples.World

/-! A single pending observation fits in one slot. Only a parked cursor
    can read that slot. Its operation, generation and saved stack stay in
    the cursor, outside the observation storage. -/
namespace Koto.Examples.Memory
open Kernel (Program Gate Label Checked Safe)
open Trampoline (Machine Cursor)

structure Allocation where
  provider : Nat
  key : Nat
  extra : Nat

def allocate (provider key defaultExtra q : Nat) : Allocation :=
  ⟨provider,key,if q = 0 then defaultExtra else q - 1⟩

theorem capacity (provider key defaultExtra q : Nat) :
    (allocate provider key defaultExtra q).extra + 1 =
      if q = 0 then defaultExtra + 1 else q := by
  unfold allocate
  split <;> simp_all <;> omega

abbrev Slab (a : Allocation) (V W : Type) :=
  Vector (Option (W × V)) (a.extra + 1)

inductive CursorState (V W : Type) where
  | running (c : Cursor V) (t : Kernel.Clock W)
  | parked (op : Kernel.Op) (frames : Kernel.Stack V) (generation credit : Nat)

structure Live (a : Allocation) (V W : Type) where
  state : CursorState V W
  host : Installed.Host
  cells : Slab a V W

variable {V W : Type} {a : Allocation} {P : Program V} {g : Gate V W}
  {loans : Lifetime.Loans} {x : Live a V W} {m : Machine V W}

def store (buf : Slab a V W) : Machine V W → Live a V W
  | ⟨.running c,t,h⟩ => ⟨.running c t,h,buf⟩
  | ⟨.parked o v ks,t,h⟩ =>
    ⟨.parked o ks t.generation t.credit,h,buf.set 0 (some (t.world,v))⟩

def read (x : Live a V W) : Option (Machine V W) :=
  match x.state with
  | .running c t => some ⟨.running c,t,x.host⟩
  | .parked o ks n k => x.cells[0].map fun (w,v) => ⟨.parked o v ks,⟨w,n,k⟩,x.host⟩

theorem snapshot (buf : Slab a V W) (m : Machine V W) : read (store buf m) = some m := by
  rcases m with ⟨(_|_),_,_⟩ <;> simp [read,store]

def start (a : Allocation) (m : Machine V W) : Live a V W :=
  store (Vector.replicate (a.extra+1) none) m

def advance (P : Program V) (g : Gate V W) (loans : Lifetime.Loans)
    (x : Live a V W) (l : Label V W) : Option (Live a V W) := do
  let m ← read x
  let n ← Trampoline.advance P g loans m l
  return store x.cells n

def execute (P : Program V) (g : Gate V W) (loans : Lifetime.Loans) :
    Live a V W → List (Label V W) → Option (Live a V W)
  | x, [] => some x
  | x, l :: ls => (advance P g loans x l).bind fun y => execute P g loans y ls

/-- A malformed parked image with an empty slot is stuck. Every
    reachable image has a readable slot whenever the machine needs one. -/
theorem exact (old : read x = some m) (ls : List (Label V W)) :
    (execute P g loans x ls).bind read = Trampoline.execute P g loans m ls ∧
    (execute P g loans x ls).isSome = (Trampoline.execute P g loans m ls).isSome := by
  induction ls generalizing m x with
  | nil => exact ⟨old,rfl⟩
  | cons l ls ih =>
    have eq : advance P g loans x l = (Trampoline.advance P g loans m l).map (store x.cells) := by
      rw [advance,old]
      change (Trampoline.advance P g loans m l).bind (fun n => some (store x.cells n)) = _
      cases Trampoline.advance P g loans m l <;> rfl
    simp only [execute,eq,Trampoline.execute]
    cases Trampoline.advance P g loans m l with
    | none => exact ⟨rfl,rfl⟩
    | some n => exact ih (snapshot x.cells n)

theorem realizes (a : Allocation) (n : Kernel.Node V W) (ls : List (Label V W)) :
    ((execute P g loans (start a (Trampoline.lower n)) ls).bind read).map Trampoline.read =
      Kernel.execute P g loans n ls := by
  unfold start
  rw [(exact (snapshot _ _) ls).1,Trampoline.exact_execution]

theorem readable (old : read x = some m) (run : execute P g loans x ls = some y) :
    ∃ q, read y = some q ∧ Trampoline.execute P g loans m ls = some q := by
  obtain ⟨eq,ready⟩ := exact (P := P) (g := g) (loans := loans) old ls
  rw [run] at eq ready
  obtain ⟨q,r⟩ := Option.isSome_iff_exists.mp ready.symm
  exact ⟨q,eq.trans r,r⟩

theorem preservation {I : Kernel.Interface V} {ambient : W → Prop}
    (checked : Checked I P) (gate : g.Valid I ambient)
    (ok : Safe I ambient slots loans initial Z n)
    (run : execute P g loans (start a (Trampoline.lower n)) ls = some y) :
    ∃ q, read y = some q ∧ Safe I ambient slots loans initial Z (Trampoline.read q) ∧
      Kernel.Frontier P g loans Z (Trampoline.read q) ∧
      Installed.replay loans n.host (ls.flatMap Label.events) = some q.host := by
  obtain ⟨q,visible,ran⟩ := readable (snapshot _ _) run
  exact ⟨q,visible,Trampoline.preservation checked gate ok ran⟩

/-- Draining this lane requires a return and no remaining borrower.
    A return by itself never frees the allocation. The closed runner
    hands the result, final clock and remaining authority to its caller. -/
inductive Runner (a : Allocation) (V W : Type) where
  | fresh
  | live (x : Live a V W)
  | closed (v : V) (time : Kernel.Clock W) (host : Installed.Host)

def openRunner (m : Machine V W) : Runner a V W → Option (Runner a V W)
  | .fresh => some (.live (start a m))
  | _ => none

def drain (P : Program V) : Runner a V W → Option (Runner a V W × Option Allocation)
  | .fresh => none
  | .closed v t h => some (.closed v t h,none)
  | .live x => do
    let some ⟨.running c,t,h⟩ := read x | none
    let .done v := Trampoline.step P c | none
    guard (h.ledger.live = [])
    return (.closed v t h,some a)

theorem open_once (a : Allocation) (m n : Machine V W) :
    openRunner m (.fresh : Runner a V W) = some (.live (start a m)) ∧
    (openRunner m (.fresh : Runner a V W)).bind (openRunner n) = none :=
  ⟨rfl,rfl⟩

theorem drain_iff :
    drain P (.live x) = some (y,released) ↔
      ∃ c t h v, read x = some ⟨.running c,t,h⟩ ∧ Trampoline.step P c = .done v ∧
        h.ledger.live = [] ∧ y = .closed v t h ∧ released = some a := by
  cases visible : read x with
  | none => simp [drain,visible]
  | some q =>
    rcases q with ⟨(_|_),t,h⟩
    · rename_i c
      cases step : Trampoline.step P c <;>
        simp [drain,visible,step,guard,eq_comm,and_assoc]
      split <;> simp_all [failure]
    · simp [drain,visible]

theorem drain_once (old : drain P (.live x) = some (y,released)) :
    released = some a ∧ drain P y = some (y,none) ∧ openRunner m y = none := by
  obtain ⟨_,_,_,_,_,_,_,rfl,rfl⟩ := drain_iff.mp old
  exact ⟨rfl,rfl,rfl⟩

theorem returned {I : Kernel.Interface V} {ambient : W → Prop}
    (checked : Checked I P) (gate : g.Valid I ambient)
    (ok : Safe I ambient slots loans initial Z n)
    (run : execute P g loans (start a (Trampoline.lower n)) ls = some y)
    (closed : drain P (.live y) = some (z,released)) :
    ∃ v t h, z = .closed v t h ∧ released = some a ∧ Z.result v ∧
      h.ledger.live = [] ∧ h.held = Z.finish.owned ∧ Kernel.Physical slots loans initial Z.finish h := by
  obtain ⟨_,_,_,_,seen,done,empty,rfl,rfl⟩ := drain_iff.mp closed
  obtain ⟨_,r,ran⟩ := readable (snapshot _ _) run
  cases Option.some.inj (r.symm.trans seen)
  obtain ⟨val,held,phys⟩ := Trampoline.completed checked gate ok ran done
  exact ⟨_,_,_,rfl,rfl,val,empty,held,phys⟩

#koto_audit capacity
#koto_audit snapshot
#koto_audit exact
#koto_audit realizes
#koto_audit readable
#koto_audit preservation
#koto_audit open_once
#koto_audit drain_iff
#koto_audit drain_once
#koto_audit returned

end Koto.Examples.Memory

/-! A single allocation can hold both the parked cursor's current view
    and the argument's retained views. The cursor uses slot zero. -/
namespace Koto.Examples.Memory
open Kernel (Program Gate Label Node)
variable {V W : Type} {a : Allocation} {P : Program V} {g : Gate V W}
  {loans : Lifetime.Loans} {x y : Live a V W}

def fill (a : Allocation) (views : List (W × V)) : Slab a V W :=
  Vector.ofFn fun i => if i.val = 0 then none else views[i.val - 1]?

/-- The payload of each input claim, including its original world.
    Neither the parked operation nor a stale slot zero belongs to it. -/
def retained (buf : Slab a V W) : Vector (Option (W × V)) a.extra :=
  Vector.ofFn fun i => buf[i.val + 1]

theorem at_slot (views : List (W × V)) (i : Nat) (h : i < a.extra) :
    (retained (fill a views))[i] = views[i]? := by
  simp [retained,fill]

theorem outside (buf : Slab a V W) (m : Trampoline.Machine V W) :
    retained (store buf m).cells = retained buf := by
  rcases m with ⟨(_|_),_,_⟩
  · rfl
  · ext i hi
    simp [retained,store]

theorem unchanged (ran : execute P g loans x ls = some y) :
    retained y.cells = retained x.cells := by
  induction ls generalizing x with
  | nil => cases Option.some.inj ran; rfl
  | cons _ _ ih =>
    rw [execute,Option.bind_eq_some_iff] at ran
    obtain ⟨z,one,rest⟩ := ran
    simp only [advance,bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at one
    obtain ⟨_,_,m,_,rfl⟩ := one
    exact (ih rest).trans (outside _ _)

/-- The provider supplies the observations in order of demand. Reject
    missing and surplus cells before entering the computation. -/
def launch (a : Allocation) (views : List (W × V))
    (P : Program V) (g : Gate V W) (loans : Lifetime.Loans)
    (p : Kernel.Term V) (readout : RunnerBoundary.Term → V) (time : Kernel.Clock W)
    (e : RunnerBoundary.Term) (k : Nat) (ls : List (Label V W)) : Option (Live a V W) := do
  let s ← Argument.run a.extra ⟨e,0⟩ k
  let .finish := Argument.tick a.extra s | none
  guard (s.used = views.length)
  let n := Kernel.enter p readout (Argument.project s.term) time
  execute P g loans (store (fill a views) (Trampoline.lower n)) ls

theorem result (buf : Slab a V W) (node : Node V W) :
    execute P g loans (store buf (Trampoline.lower node)) ls = some y →
    ∃ q, read y = some q ∧
      Kernel.execute P g loans node ls = some (Trampoline.read q) ∧
      retained y.cells = retained buf := by
  intro ran
  obtain ⟨q,r,h⟩ := readable (snapshot _ _) ran
  refine ⟨q,r,?_,(unchanged ran).trans (outside _ _)⟩
  rw [← Trampoline.exact_execution,h]
  rfl

theorem replay (buf : Slab a V W) (node : Node V W) :
    Kernel.execute P g loans node ls = some m ↔
      ∃ y q, execute P g loans (store buf (Trampoline.lower node)) ls = some y ∧
        read y = some q ∧ Trampoline.read q = m ∧ retained y.cells = retained buf := by
  constructor
  · intro ran
    have eq := (exact (P := P) (g := g) (loans := loans)
      (snapshot buf (Trampoline.lower node)) ls).1
    rw [← Trampoline.exact_execution,← eq] at ran
    obtain ⟨q,h,rfl⟩ := Option.map_eq_some_iff.mp ran
    obtain ⟨y,exec,r⟩ := Option.bind_eq_some_iff.mp h
    exact ⟨y,q,exec,r,rfl,(unchanged exec).trans (outside _ _)⟩
  · rintro ⟨y,q,ran,r,rfl,_⟩
    obtain ⟨_,s,eq,_⟩ := result _ _ ran
    cases Option.some.inj (s.symm.trans r)
    exact eq

theorem launch_iff (views : List (W × V)) :
    Argument.execute P g loans p readout time a.extra e k ls = some (views.length,m) ↔
    ∃ y q, launch a views P g loans p readout time e k ls = some y ∧
      read y = some q ∧ Trampoline.read q = m ∧ retained y.cells = retained (fill a views) := by
  unfold Argument.execute launch
  cases Argument.run a.extra ⟨e,0⟩ k with
  | none => simp
  | some s =>
    simp only [bind, Option.bind_some]
    cases Argument.tick a.extra s <;> try simp
    by_cases n : s.used = views.length
    · simpa [guard,n,Option.bind_eq_some_iff] using
        (replay (P := P) (g := g) (loans := loans) (ls := ls) (m := m)
          (fill a views) (Kernel.enter p readout (Argument.project s.term) time))
    · simp [guard,n,Option.bind_eq_some_iff,failure]

theorem recover (ran : launch a views P g loans p readout time e k ls = some y) :
    ∃ q, read y = some q ∧
      Argument.execute P g loans p readout time a.extra e k ls =
        some (views.length,Trampoline.read q) ∧
      retained y.cells = retained (fill a views) := by
  simp only [launch,bind,Option.bind_eq_some_iff] at ran
  obtain ⟨s,prep,ready⟩ := ran
  cases done : Argument.tick a.extra s <;> rw [done] at ready <;> try contradiction
  by_cases count : s.used = views.length
  · simp [guard,count] at ready
    obtain ⟨q,r,h,same⟩ := result _ _ ready
    exact ⟨q,r,by simp [Argument.execute,prep,done,h,count],same⟩
  · simp [guard,count,failure] at ready

/-- Retained inputs coexist with the cursor even while the computation
    is parked and a borrower still holds a buffer. -/
theorem mounted {I : Kernel.Interface V} {ambient : W → Prop} {Z : Kernel.Port V}
    (checked : Kernel.Checked I P) (gate : g.Valid I ambient)
    (sup : StagedExecution.Supplies c e) (world : ambient time.world)
    (fits : Installed.fits slots c.input.owned)
    (body : Kernel.Typed I [Kernel.Argument (Argument.contract c) readout] Z.effects
      c.input p Z.result Z.finish)
    (ran : launch a views P g loans p readout time e k ls = some y) :
    views.length = Argument.width c.argument ∧ views.length ≤ a.extra ∧
    (∀ i (hi : i < views.length), y.cells[i+1]? = some (some views[i])) ∧
    ∃ q, read y = some q ∧ Kernel.Safe I ambient slots loans c.input.owned Z (Trampoline.read q) ∧
      Kernel.Frontier P g loans Z (Trampoline.read q) ∧ Kernel.Custody c loans q.host := by
  obtain ⟨q,r,exec,kept⟩ := recover ran
  obtain ⟨count,room,safe,next,custody,_⟩ :=
    Argument.soundness (Z := Z) checked gate sup world fits body exec
  refine ⟨count,room,?_,q,r,safe,next,custody⟩
  intro i hi
  have bound := Nat.lt_of_lt_of_le hi room
  have eq := at_slot (a := a) views i bound
  rw [← kept, List.getElem?_eq_getElem hi] at eq
  simp only [retained,Vector.getElem_ofFn] at eq
  rw [Vector.getElem?_eq_getElem (by omega)]
  exact congrArg some eq

theorem suffix (pre : execute P g loans x before = some y) (ls : List (Label V W)) :
    execute P g loans x (before ++ ls) = execute P g loans y ls := by
  induction before generalizing x with
  | nil => cases Option.some.inj pre; rfl
  | cons l rest ih =>
    rw [execute,Option.bind_eq_some_iff] at pre
    obtain ⟨z,h,tail⟩ := pre
    rw [List.cons_append,execute,h]
    exact ih tail

/-- A worker needs only the live cursor at the cut. It neither rereads
    the argument nor replays any event from the prefix. -/
theorem continueFrom (pre : launch a views P g loans p readout time e k before = some x)
    (ls : List (Label V W)) :
    launch a views P g loans p readout time e k (before ++ ls) =
      execute P g loans x ls := by
  unfold launch at *
  cases s : Argument.run a.extra ⟨e,0⟩ k with
  | none => simp [s] at pre
  | some u =>
    cases done : Argument.tick a.extra u <;> simp [s,done] at pre ⊢
    by_cases count : u.used = views.length
    · simp [guard,count] at pre ⊢
      exact suffix pre ls
    · simp [guard,count,failure] at pre

/-- A change of layout preserves both the host ledger and the payload
    in every argument slot, including the world of each observation. -/
theorem handoff {I : Kernel.Interface V} {ambient : W → Prop}
    {Op : Type} {Answer : Op → Type} {X : Type}
    {plan : StagedExecution.Body Op Answer X} {κ : Kernel.Codec V}
    (checked : Kernel.Checked I P) (gate : g.Valid I ambient) (agree : κ.agrees P)
    (sup : StagedExecution.Supplies c e) (world : ambient time.world)
    (fits : Installed.fits slots c.input.owned)
    (body : Kernel.Typed I [Kernel.Argument (Argument.contract c) readout] d
      c.input p (κ.port d c.output).result c.output.state)
    (pre : launch a views P g loans p readout time e k before = some x)
    (cursor : read x = some q)
    (cut : Trampoline.read q = ⟨.active (Kernel.expand κ b),t,h⟩)
    (image : Branch.matchCode graph pc b = true)
    (runtime : StagedExecution.Run plan slots loans (.running graph pc h) events
      (.running fresh dst j)) :
    ∃ rest ls y q', execute P g loans x ls = some y ∧ read y = some q' ∧
      Trampoline.read q' = ⟨.active (Kernel.expand κ rest.source.program),t,j⟩ ∧
      ls.flatMap Label.events = events ∧ Kernel.Custody c loans j ∧
      StagedExecution.Live slots loans c fresh dst j rest ∧
      retained y.cells = retained x.cells ∧ retained y.cells = retained (fill a views) := by
  obtain ⟨m,readable,started,_⟩ := recover pre
  cases Option.some.inj (readable.symm.trans cursor)
  rw [cut] at started
  obtain ⟨rest,ls,full,_,io,held,live,_⟩ := Argument.installed
    (d := d) checked gate agree sup world fits body started image runtime
  obtain ⟨y,n,done,r,eq,kept⟩ := (launch_iff views).mp full
  rw [continueFrom pre] at done
  exact ⟨rest,ls,y,n,done,r,eq,io,held,live,unchanged done,kept⟩

/-- Even across changes to the syntax of the residual, the original
    interpreter can replay the polls with the same argument cells. -/
theorem live_handoff {I : Kernel.Interface V} {ambient : W → Prop} {κ : Kernel.Codec V}
    (checked : Kernel.Checked I P) (gate : g.Valid I ambient) (agree : κ.agrees P)
    (sup : StagedExecution.Supplies c e) (world : ambient time.world)
    (fits : Installed.fits slots c.input.owned)
    (body : Kernel.Typed I [Kernel.Argument (Argument.contract c) readout] d
      c.input p (κ.port d c.output).result c.output.state)
    (pre : launch a views P g loans p readout time e k before = some x)
    (cursor : read x = some q)
    (cut : Trampoline.read q = ⟨.active (Kernel.expand κ b),t,h⟩)
    (image : Branch.matchCode graph pc b = true)
    (plan : LiveRevision.Plan graph events) (play : plan.play slots pc = some dst)
    (host : Installed.replay loans h events = some j) :
    ∃ rest : BranchExecution.State, ∃ ls y q' next,
      execute P g loans x ls = some y ∧ read y = some q' ∧
      Trampoline.read q' = ⟨.active (Kernel.expand κ rest.source.program),t,j⟩ ∧
      ls.flatMap Label.events = events ∧ Kernel.Custody c loans j ∧
      EndpointBehavior.normal rest.source.program = EndpointBehavior.normal next ∧
      StagedExecution.Live slots loans c dst.code dst.pc j ⟨⟨next,rest.source.state⟩,rest.lifetime⟩ ∧
      retained y.cells = retained x.cells ∧ retained y.cells = retained (fill a views) := by
  obtain ⟨m,readable,started,_⟩ := recover pre
  cases Option.some.inj (readable.symm.trans cursor)
  rw [cut] at started
  have ty := sup.1.2.exact.1
  obtain ⟨paid,room,n,v,steps,val,cost,exec⟩ := (Argument.execute_iff ty).mp started
  obtain ⟨rest,ls,next,run,io,held,same,live,_⟩ := LiveRevision.installed_execution
    (d := d) checked gate agree (Argument.supply sup) (steps.evaluates val) world fits body exec
    image plan play host
  have full : Argument.execute P g loans p readout time a.extra e k (before ++ ls) =
      some (views.length,⟨.active (Kernel.expand κ rest.source.program),t,j⟩) :=
    (Argument.execute_iff ty).mpr ⟨paid,room,n,v,steps,val,cost,run⟩
  obtain ⟨y,u,done,r,eq,kept⟩ := (launch_iff views).mp full
  rw [continueFrom pre] at done
  exact ⟨rest,ls,y,u,next,done,r,eq,io,held,same,live,unchanged done,kept⟩

/-- Hand the retained cells back to the caller on drain. -/
def handBack (P : Program V) : Runner a V W →
    Option (Runner a V W × Option (Vector (Option (W × V)) a.extra))
  | .fresh => none
  | .closed v t h => some (.closed v t h,none)
  | .live z => (drain P (.live z)).map fun r => (r.1,some (retained z.cells))

theorem handBack_once (ran : launch a views P g loans p readout time e k ls = some y)
    (exit : handBack P (.live y) = some (z,packet)) :
    packet = some (retained (fill a views)) ∧ handBack P z = some (z,none) ∧
    ∃ v t h, z = .closed v t h ∧ h.ledger.live = [] := by
  obtain ⟨_,_,_,kept⟩ := recover ran
  rw [handBack, Option.map_eq_some_iff] at exit
  obtain ⟨⟨r,alloc⟩,done,eq⟩ := exit
  obtain ⟨_,_,_,_,_,_,empty,rfl,_⟩ := drain_iff.mp done
  cases eq
  exact ⟨by rw [kept],rfl,_,_,_,rfl,empty⟩

#koto_audit at_slot
#koto_audit outside
#koto_audit unchanged
#koto_audit launch_iff
#koto_audit mounted
#koto_audit continueFrom
#koto_audit handoff
#koto_audit live_handoff
#koto_audit handBack_once

end Koto.Examples.Memory

/-! Load a guarded source binding into the existing slab. Guard
    observations keep their entry world. The pending operation uses
    slot zero and can move to a later world on resumption. -/
namespace Koto.Examples.Memory
open Kernel (Interface Gate Port Label)
open SourceEntry (Source Inputs Judgment WellFormed Supplies Start Enter Config Linked History)
variable {C V W : Type} {I : Interface V} {D : SourceEntry.Definitions V}
  {g : Gate V W} {ambient : W → Prop} {loans : Lifetime.Loans}
  {e : Source C V V k} {u : Inputs V W} {a : Start V V W} {w : W}
  {layout : Allocation} {x y : Live layout V W} {m : Config V W}
  {slots : Installed.Slots} {X : Port V}

def viewsAt (w : W) (a : Start V V W) := a.observations.map (w, ·)

/-- Only the Live record is stored. No source derivation or ownership
    certificate is an argument to this function. -/
def install (layout : Allocation) (s : LexicalOwnership.Schema)
    (e : Source C V V k) (u : Inputs V W) : Option (Live layout V W) := do
  let plan ← OwnershipPlan.compile e.argument s
  let .token origin := plan.value
  let r : Sequence.Resource := ⟨k,u.owners k origin⟩
  let xs := (e.inspect.run ⟨e.policy,r⟩).1
  guard (xs.length ≤ layout.extra)
  let a := SourceEntry.make e u xs r (OwnershipPlan.row u.owners plan.residual)
  return store (fill layout (viewsAt u.clock.world a)) (Trampoline.lower a.node)

structure Mounted (I : Interface V) (D : SourceEntry.Definitions V) (g : Gate V W)
    (ambient : W → Prop) (slots : Installed.Slots) (loans : Lifetime.Loans)
    (X : Port V) (a : Start V V W) (w : W) (m : Config V W) (x : Live layout V W) : Prop where
  link : Linked I D g ambient slots loans X a m
  room : a.observations.length ≤ layout.extra
  cells : retained x.cells = retained (fill layout (viewsAt w a))
  cursor : ∃ q, read x = some q ∧ Trampoline.read q = m.lower

theorem install_exact (layout : Allocation) (loans : Lifetime.Loans)
    (d : Judgment I Γ s session e t X) (wf : WellFormed I D)
    (inputs : Supplies Γ s slots u) (gate : g.Valid I ambient) (world : ambient u.clock.world) :
    ∃ a, (∀ b, Enter s e u b ↔ b = a) ∧
      ((∃ x, install layout s e u = some x) ↔ a.observations.length ≤ layout.extra) ∧
      ∀ x, install layout s e u = some x →
        Mounted I D g ambient slots loans X a u.clock.world (SourceEntry.start e u a) x := by
  obtain ⟨a,unique,_,_,⟨origin,out,plan,_⟩,lower,link⟩ :=
    SourceEntry.soundness loans d wf inputs gate world
  refine ⟨a,unique,?_⟩
  cases d with
  | letOwner _ inspect _ _ =>
    have eq := (SourceEntry.begin_unique inspect plan u a).mp ((unique a).mpr rfl)
    subst a
    let r : Sequence.Resource := ⟨k,u.owners k origin⟩
    let xs := (e.inspect.run ⟨e.policy,r⟩).1
    by_cases fits : xs.length ≤ layout.extra
    · have mounted : install layout s e u = some (store
          (fill layout (viewsAt u.clock.world (SourceEntry.make e u xs r (OwnershipPlan.row u.owners out))))
          (Trampoline.lower (SourceEntry.make e u xs r (OwnershipPlan.row u.owners out)).node)) := by
        unfold install
        rw [plan]
        unfold xs r at fits ⊢
        simp [guard,fits]
      rw [mounted]
      refine ⟨⟨fun _ => fits,fun _ => ⟨_,rfl⟩⟩,?_⟩
      intro x ok
      cases Option.some.inj ok
      exact ⟨link,fits,outside _ _,_,snapshot _ _,(Trampoline.read_lower _).trans lower.symm⟩
    · have fail : install layout s e u = none := by
        unfold xs r at fits
        simp [install,plan,guard,fits,failure]
      exact ⟨⟨by simp [fail],fun h => False.elim (fits h)⟩,by simp [fail]⟩

theorem Mounted.slot (h : Mounted I D g ambient slots loans X a w m x)
    (i : Nat) (lt : i < a.observations.length) :
    x.cells[i+1]? = some (some (w,a.observations[i])) := by
  have bound := Nat.lt_of_lt_of_le lt h.room
  have eq := at_slot (a := layout) (viewsAt w a) i bound
  rw [← h.cells] at eq
  simp only [viewsAt,List.getElem?_map,List.getElem?_eq_getElem lt,Option.map_some,
    retained,Vector.getElem_ofFn] at eq
  rw [Vector.getElem?_eq_getElem (by omega)]
  exact congrArg some eq

/-- Continue from the actual saved cursor for every subsequent input
    sequence. Neither guard evaluation nor the prefix is repeated. -/
theorem Mounted.execution (h : Mounted I D g ambient slots loans X a w m x)
    (ls : List (Label V W)) :
    ((execute D.lower g loans x ls).bind read).map Trampoline.read =
      Kernel.execute D.lower g loans m.lower ls := by
  obtain ⟨q,ok,eq⟩ := h.cursor
  rw [(exact ok ls).1,Trampoline.steps,eq]

theorem Mounted.run (wf : WellFormed I D) (gate : g.Valid I ambient)
    (h : Mounted I D g ambient slots loans X a w m x)
    (ran : execute D.lower g loans x ls = some y) :
    ∃ n, History (I.frame a.inventory) D g loans m ls n ∧
      Mounted I D g ambient slots loans X a w n y := by
  obtain ⟨_,old,_⟩ := h.cursor
  obtain ⟨q,ok,_⟩ := readable old ran
  have eq := h.execution ls
  rw [ran,Option.bind_some,ok,Option.map_some] at eq
  obtain ⟨n,hist,lower⟩ := (h.link.accepts _ _).mp eq.symm
  exact ⟨n,hist,h.link.after wf gate hist,h.room,(unchanged ran).trans h.cells,q,ok,lower.symm⟩

theorem Mounted.replay (wf : WellFormed I D) (gate : g.Valid I ambient)
    (h : Mounted I D g ambient slots loans X a w m x)
    (hist : History (I.frame a.inventory) D g loans m ls n) :
    ∃ y, execute D.lower g loans x ls = some y ∧
      Mounted I D g ambient slots loans X a w n y := by
  have eq := (h.execution ls).trans ((h.link.accepts _ n.lower).mpr ⟨n,hist,rfl⟩)
  obtain ⟨q,r,lower⟩ := Option.map_eq_some_iff.mp eq
  obtain ⟨y,ran,ok⟩ := Option.bind_eq_some_iff.mp r
  exact ⟨y,ran,h.link.after wf gate hist,h.room,(unchanged ran).trans h.cells,q,ok,lower⟩

theorem Mounted.refused (h : Mounted I D g ambient slots loans X a w m x)
    (ls : List (Label V W)) :
    execute D.lower g loans x ls = none ↔
      ¬ ∃ n, History (I.frame a.inventory) D g loans m ls n := by
  rw [← h.link.rejects,← h.execution]
  cases run : execute D.lower g loans x ls with
  | none => simp
  | some y =>
    obtain ⟨_,old,_⟩ := h.cursor
    obtain ⟨q,r,_⟩ := readable old run
    simp [r]

theorem Mounted.parked (h : Mounted I D g ambient slots loans X a w m x)
    (saved : m.control = .saved o v ks) :
    x.state = .parked o (ks.map SourceEntry.Wrapper.lower) m.time.generation m.time.credit ∧
      x.cells[0] = some (m.time.world,v) ∧ x.host = m.host := by
  obtain ⟨q,ok,eq⟩ := h.cursor
  simp only [SourceEntry.Config.lower,saved,SourceEntry.Control.lower] at eq
  cases state : x.state with
  | running =>
    simp only [read,state,Option.some.injEq] at ok
    subst q
    simp [Trampoline.read,Trampoline.Control.read] at eq
  | parked =>
    simp only [read,state,Option.map_eq_some_iff] at ok
    obtain ⟨⟨world,arg⟩,cell,rfl⟩ := ok
    simp only [Trampoline.read,Trampoline.Control.read,Kernel.Node.mk.injEq,
      Kernel.Focus.parked.injEq] at eq
    obtain ⟨⟨rfl,rfl,rfl⟩,clock,owner⟩ := eq
    rw [← clock]
    exact ⟨rfl,cell,owner⟩

private theorem completed_iff (P : Kernel.Program V) (c : Trampoline.Cursor V)
    (typed : Kernel.Typed I [] d s (Trampoline.reflect c) B t) :
    (∃ v, Trampoline.step P c = .done v) ↔
      OwnedContext.Returned (.active (Trampoline.reflect c)) := by
  have eq : (∃ v, Trampoline.step P c = .done v) ↔
      ∃ v, Kernel.inspect P (Trampoline.reflect c) = .done v := by
    rw [← Trampoline.step_reflect]
    cases Trampoline.step P c <;> simp [Trampoline.View.read]
  rw [eq]
  generalize Trampoline.reflect c = p at typed ⊢
  constructor
  · rintro ⟨v,ok⟩
    cases (Kernel.inspect_exact typed).mp ok
    trivial
  · intro returned
    cases typed <;> try contradiction
    rename_i atom
    obtain ⟨v,raw,_⟩ := atom.closed
    exact ⟨v,by simp [Kernel.inspect,raw]⟩

theorem Mounted.drain (h : Mounted I D g ambient slots loans X a w m x) :
    (∃ z packet, handBack D.lower (.live x) = some (z,packet)) ↔
      OwnedContext.Returned m.lower.focus ∧ m.host.ledger.live = [] := by
  have safe := h.link.target.live.safe
  obtain ⟨q,ok,eq⟩ := h.cursor
  have host : m.host = q.host := (congrArg Kernel.Node.host eq).symm
  rw [← eq,host]
  rw [← eq] at safe
  obtain ⟨world,s,hosted,typed⟩ := safe
  have drained : (∃ z packet, handBack D.lower (.live x) = some (z,packet)) ↔
      ∃ z released, Memory.drain D.lower (.live x) = some (z,released) := by
    constructor
    · rintro ⟨z,packet,exit⟩
      rw [handBack,Option.map_eq_some_iff] at exit
      obtain ⟨⟨r,alloc⟩,done,_⟩ := exit
      exact ⟨r,alloc,done⟩
    · rintro ⟨z,released,done⟩
      exact ⟨z,_,by rw [handBack,done,Option.map_some]⟩
  rw [drained]
  rcases q with ⟨(_|_),t,b⟩
  · rename_i c
    change Kernel.Typed _ [] _ _ (Trampoline.reflect c) _ _ at typed
    change _ ↔ OwnedContext.Returned (.active (Trampoline.reflect c)) ∧ b.ledger.live = []
    rw [← completed_iff D.lower c typed]
    constructor
    · rintro ⟨z,released,done⟩
      obtain ⟨_,_,_,v,seen,finished,empty,_⟩ := drain_iff.mp done
      cases Option.some.inj (ok.symm.trans seen)
      exact ⟨⟨v,finished⟩,empty⟩
    · rintro ⟨⟨v,finished⟩,empty⟩
      exact ⟨_,_,drain_iff.mpr ⟨c,t,b,v,ok,finished,empty,rfl,rfl⟩⟩
  · simp [drain_iff,ok,Trampoline.read,Trampoline.Control.read,OwnedContext.Returned]

theorem Mounted.closed (h : Mounted I D g ambient slots loans X a w m x)
    (exit : handBack D.lower (.live x) = some (z,packet)) :
    packet = some (retained (fill layout (viewsAt w a))) ∧
      handBack D.lower z = some (z,none) ∧
      m.host.held = a.caller.map Prod.snd ∧ m.host.ledger.retired = [a.owner] ∧
      m.host.ledger.live = [] := by
  obtain ⟨ret,empty⟩ := h.drain.mp ⟨z,packet,exit⟩
  obtain ⟨_,held,retired⟩ := h.link.owner.1.resolve_right (fun late => late.1 ret)
  rw [handBack,Option.map_eq_some_iff] at exit
  obtain ⟨⟨r,alloc⟩,done,eq⟩ := exit
  obtain ⟨_,_,_,_,_,_,_,rfl,rfl⟩ := drain_iff.mp done
  cases eq
  exact ⟨congrArg some h.cells,rfl,held,retired,empty⟩

#koto_audit install_exact
#koto_audit Mounted.slot
#koto_audit Mounted.execution
#koto_audit Mounted.run
#koto_audit Mounted.replay
#koto_audit Mounted.refused
#koto_audit Mounted.parked
#koto_audit Mounted.drain
#koto_audit Mounted.closed

end Koto.Examples.Memory
