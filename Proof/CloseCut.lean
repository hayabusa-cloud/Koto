import Proof.OwnedContext
import Proof.PendingClients

/-! Two placements of one question. The answer, delimiter and ambient
    resources are the same. The saved session obligation changes. -/
namespace Koto.CloseCut
open Kernel
open Sequence (Resource State)
open OwnedContext (Surround Residual)

inductive Timing where
  | before
  | after

def waiting : State := ⟨[],some .end⟩
def finished : State := ⟨[],none⟩

def cut : Timing → State
  | .before => waiting
  | .after => finished

def frames : Timing → Stack Bool
  | .before => [.bind (.action .close)]
  | .after => []

def bit : SortOf Bool := fun _ => True

def port (atCut : Timing) : Port Bool :=
  ⟨fun o s => o = .ask ∧ s = cut atCut,bit,finished⟩

def signature (i : Timing) : Interface Bool where
  input _ := bit
  answer _ := bit
  fn _ := ⟨bit,finished,(port i).effects,bit,finished⟩
  region _ := ⟨port i,port i⟩
  eval _ := bit
  reply _ := bit

def program (m : Depth) (clause : Clause Bool) : Program Bool where
  code _ := .ret (.var 0)
  handler _ := generic m (.ret (.var 0)) fun _ => some clause
  pureValue _ := true
  reply _ b := b

def resume : Clause Bool := .resume (.var 0) (.ret (.var 0))

private theorem admitted (m : Depth)
    (arm : Arm (signature i) bit (cut i) (port i) (port i) [bit] (cut i) c) :
    Checked (signature i) (program m c) where
  code _ := .ret (.var rfl)
  handler _ := by
    refine ⟨.ret (.var rfl),fun _ _ row _ => row,?_⟩
    rintro o s mode clause ⟨rfl,rfl⟩ found
    change some (m,c) = some (mode,clause) at found
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj found)
    cases m <;> exact ⟨fun _ => .refl _,arm⟩
  pureValue _ _ _ _ := trivial
  reply _ _ := trivial

theorem checked (m : Depth) (i : Timing) : Checked (signature i) (program m resume) :=
  admitted m (.resume (.var rfl) (.ret (.var rfl)))

/-- The answer sort is tested with a variable by `Hole.formal`. The
    stack itself comes from exposing the question in the running term. -/
theorem saved (i : Timing) (m : Depth) (v : Bool) :
    let p := plug (frames i) (.perform .ask (.lit v))
    let ks := capture m 0 (frames i)
    Exposed (program m resume) p .ask v (frames i) ∧
    Hole (signature i) ks bit (cut i) (port i) ∧
    Step (program m resume) (.handle 0 p) ((resume.sub (single v)).fill ks) ∧
    Typed (signature i) [] (port i).effects (cut i)
      ((resume.sub (single v)).fill ks) bit finished := by
  intro p ks
  have seen : Exposed (program m resume) p .ask v (frames i) := by
    cases i
    · exact .bind (.perform rfl)
    · exact .perform rfl
  have typed : Typed (signature i) [] (port i).effects (cut i) p bit finished := by
    cases i
    · exact .bind (.perform (.lit trivial) ⟨rfl,rfl⟩) (.action .close)
    · exact .perform (.lit trivial) ⟨rfl,rfl⟩
  have hole := (seen.cut (checked m i) typed).2.2
  have savedHole : Hole (signature i) ks bit (cut i) (port i) := by
    have h := captured (m := m) (h := 0) (I := signature i) hole (fun _ => .refl _)
    cases m <;> exact h
  have arm : Arm (signature i) bit (cut i) (port i) (port i) [] (cut i)
      (resume.sub (single v)) := .resume (.lit trivial) (.ret (.var rfl))
  exact ⟨seen,savedHole,.capture seen rfl,arm.fill savedHole⟩

/-- Mutation test. Elaborate the pending bind as the empty stack. A
    reinstalled deep handler does not repair the missing action. -/
theorem forgotten_close (m : Depth) :
    ¬ Hole (signature .before) (capture m 0 []) bit waiting (port .before) := by
  intro hole
  have h := hole.formal
  cases m with
  | shallow => cases h
  | deep => cases h with | handle inner _ => cases inner

theorem discard_iff (m : Depth) (i : Timing) :
    (∃ p, Checked (signature i) (program m (.stop p))) ↔ i = .after := by
  constructor
  · rintro ⟨p,h⟩
    have eq := stop_requires_identity (o := .ask) (s := cut i) (m := m) (p := p)
      (h.handler 0) ⟨rfl,rfl⟩ rfl
    cases i <;> cases m <;> first | rfl | cases eq
  · rintro rfl
    exact ⟨.ret (.var 0),admitted m (.stop rfl (.ret (.var rfl)))⟩

open OpenHandler (Frames)
open OpenHandler.Pending (Use observe)

def savedBody : Timing → Frames Unit (fun _ => Bool) (Unit × Bool) Bool
  | .before => .act (fun _ => .close) (.ret Prod.snd)
  | .after => .ret Prod.snd

/-- In this slice the structural discard test and the kernel's checked
    stop agree. State equality alone is not a general discard test. -/
theorem discard_agrees (m : Depth) (i : Timing) :
    observe (savedBody i) () (fun _ : Unit => False) id .discard none ↔
    ∃ p, Checked (signature i) (program m (.stop p)) := by
  rw [discard_iff]
  cases i <;> simp [observe,savedBody,OpenHandler.quiet]

/-- Terminal disposition is a separate observation, never an Arm.stop.
    The policy names the disposition and certifies the actual authority
    flow. A consumed slot has no further observation. -/
def dispose {D : Type} (permit : D → State → State → Prop) (i : Timing) (m : Depth)
    (rs : List Resource) (u : Use Bool D) :
    Option (Stack Bool) × State → Option (Stack Bool) × State → Prop
  | (some ks,s), (none,t) =>
      ks = capture m 0 (frames i) ∧ s = (cut i).frame rs ∧ t = finished.frame rs ∧
      observe (savedBody i) () (fun d => permit d s t) id u none
  | _, _ => False

theorem terminal {D : Type} (permit : D → State → State → Prop) (d : D)
    (m : Depth) (v : Bool) (rs : List Resource) :
    let ks := capture m 0 (frames .before)
    let slot := (some ks,waiting.frame rs)
    let spent := (none,finished.frame rs)
    Hole (signature .before) ks bit waiting (port .before) ∧
    ¬ dispose permit .before m rs .discard slot spent ∧
    (dispose permit .before m rs (.abort d) slot spent ↔
      permit d (waiting.frame rs) (finished.frame rs)) ∧
    (∀ u next, ¬ dispose permit .before m rs u spent next) := by
  refine ⟨(saved .before m v).2.1,by simp [dispose,observe,savedBody,OpenHandler.quiet],
    by simp [dispose,observe,cut],?_⟩
  rintro u ⟨_|ks,t⟩ <;> simp [dispose]

open LexicalOwnership (check)
def argument : LexicalOwnership.Term (.resource .fd) :=
  .bind (.pair (.handle (k := .fd) 2) .unit) (.pair (.get 0) .unit) (.get 2)

def schema : LexicalOwnership.Schema := [(0,.fd),(1,.buffer)]

theorem lexical :
    OwnershipPlan.compile argument schema = some ⟨.token 0,[(1,⟨.buffer,1⟩)],[]⟩ ∧
    check (.pair (.get (k := .fd) 0) (.get (k := .fd) 0)) schema = none ∧
    check (.bind (.handle (k := .fd) 2) (.get 0) .unit) schema = none :=
  ⟨rfl,rfl,rfl⟩

def source : Timing → Term Bool
  | .before => .bind (.perform .ask (.var 0)) (.action .close)
  | .after => .bind (.action .close) (.perform .ask (.var 1))

def question (v : Bool) : GuardRead.Body Bool Bool Resource :=
  .read (.check .name v) (fun _ => .give .name)

def moved : Resource := ⟨.fd,0⟩
def rest : List Resource := [⟨.buffer,1⟩,⟨.fd,3⟩]
def clock : Clock Unit := ⟨(),0,0⟩
def gate : Gate Bool Unit := ⟨fun _ _ => true,fun _ _ _ _ => true⟩
def loans : Lifetime.Loans := fun _ => []
def slots : Installed.Slots := Installed.slotsOf (moved :: rest)
def assign (xs : List Bool) := single (xs.headD false)
def first (i : Timing) (v : Bool) :=
  OwnedContext.start (.handle 0 (source i)) assign ([v],⟨id,moved⟩) rest clock

/-- Specialize the general result to both orders. One caller buffer
    survives the let, and the extra file descriptor enters by framing. -/
theorem run (m : Depth) (i : Timing) (v : Bool)
    (ran : execute (program m resume) gate loans (first i v) ls = some n) :
    Residual (signature i) (fun _ => True) slots loans (port i) moved rest n := by
  have typed : Typed (signature i) [bit] (port i).effects waiting (source i) bit finished := by
    cases i
    · exact .bind (.perform (.var rfl) ⟨rfl,rfl⟩) (.action .close)
    · exact .bind (.action .close) (.perform (.var rfl) ⟨rfl,rfl⟩)
  have around : Surround (signature i) [bit] (port i) [.handler 0] (port i) :=
    .handle .nil (.refl _)
  have valid : gate.Valid (signature i) (fun _ => True) :=
    ⟨by intros; trivial,by intros; trivial⟩
  have args : ∀ xs, Assign [bit] [] (assign xs) := fun _ => assign_single (A := bit) trivial
  have reads : GuardRead.Typed .name (question v) := .read .borrow (fun _ => .give .name)
  have h := OwnedContext.sound (loans := loans) (t := clock) lexical.1 (fun _ x => x)
    [⟨.fd,3⟩] (by decide) (Installed.fits_of_distinct (by decide)) id ⟨id,moved⟩ reads
    args typed around rfl (checked m i) valid trivial
  exact (h.2.2.2.2 ls n ran).1

def untilClose : Timing → List (Label Bool Unit)
  | .before => [.silent,.silent]
  | .after => []

def schedule (m : Depth) (i : Timing) : List (Label Bool Unit) :=
  untilClose i ++ [.io (.poll .close ⟨⟨0,.wouldBlock⟩,false⟩),
    .io (.poll .close ⟨⟨0,.ok⟩,true⟩)] ++
    (match i with | .before => [] | .after => [.silent,.silent]) ++
    m.select [] [.silent] ++ [.silent,.silent,.io (.poll (.release moved) ⟨⟨0,.ok⟩,true⟩)]

/-- A retry, the required close, then the release, in the interpreter.
    Trying to release in place of the close has no successor. -/
theorem exercise (m : Depth) (i : Timing) (v : Bool) :
    execute (program m resume) gate loans (first i v) (schedule m i) =
      some ⟨.active (.ret (.lit true)),clock,⟨rest,{ retired := [moved] }⟩⟩ ∧
    execute (program m resume) gate loans (first i v)
      (untilClose i ++ [.io (.poll (.release moved) ⟨⟨0,.ok⟩,true⟩)]) = none := by
  cases m <;> cases i <;> exact ⟨rfl,rfl⟩

end Koto.CloseCut
