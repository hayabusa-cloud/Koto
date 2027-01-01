import Proof.KernelExperiments
import Proof.KernelDispatch

/-! Two strict boundaries for method replacement. Equal observations
    need not come from equal syntax. Testing only the empty stack can
    miss a distinction that an ordinary handler observes for free. -/
namespace Koto.Kernel.Replacement.Interception
open Joint.Dispatch (api requests service)
open Relational (read)
open Relational.Sequencing (Agree)

def idle : Sequence.State := ⟨[],none⟩

def env : Environment Bool Unit where
  api := api idle
  gate := ⟨fun _ _ => true,fun _ _ _ _ => false⟩
  ambient _ := True
  slots _ := .fd
  loans _ := []
  initial := []
  valid := ⟨fun _ _ _ _ => trivial,fun _ _ _ _ _ _ _ => trivial⟩

def answer (b : Bool) : Program Bool where
  code i := .bind (.perform (.user i) (.var 0)) (.ret (.lit b))
  handler _ := ⟨.ret (.var 0),fun _ => some (.shallow,.resume (.lit true) (.ret (.var 0)))⟩
  pureValue _ := false
  reply _ v := v

theorem checked (b : Bool) : Checked env.api (answer b) := by
  refine ⟨fun i => .bind (.perform (.var rfl) ⟨i,rfl⟩) (.ret (.lit trivial)),
    ?_,fun _ _ _ _ => trivial,fun _ _ => trivial⟩
  intro h
  refine ⟨.ret (.var rfl),fun _ _ row _ => row,?_⟩
  intro o s m c _ lookup
  cases Option.some.inj lookup
  exact ⟨fun _ => .refl _,.resume (.lit trivial) (.ret (.var rfl))⟩

def clock : Clock Unit := ⟨(),0,1⟩
def owner : Installed.Host := ⟨[],{}⟩

def waiting (i : Nat) (v b : Bool) (t : Clock Unit) (h : Installed.Host) : Node Bool Unit :=
  ⟨.parked (.user i) v [.bind (.ret (.lit b))],t,h⟩

def run (m : Node Bool Unit) (ls : List (Label Bool Unit)) :=
  (execute (answer true) env.gate env.loans m ls).map (read (answer true) id)

private theorem blocked (i : Nat) (v : Bool) (t : Clock Unit) (h : Installed.Host)
    (ls : List (Label Bool Unit)) :
    run (waiting i v true t h) ls = run (waiting i v false t h) ls := by
  induction ls generalizing h with
  | nil => rfl
  | cons l ls ih =>
    cases l with
    | resume =>
      rcases t with ⟨_,_,_|_⟩ <;> simp [run,execute,waiting,advance,env,guard] <;> rfl
    | io e =>
      cases e with
      | host e =>
        unfold run
        simp only [waiting,execute,advance]
        cases Installed.observe env.loans h (.host e) with
        | none => rfl
        | some j => exact ih j
      | poll => rfl
    | _ => rfl

/-- At the empty stack every request agrees, for every entry,
    argument, world clock, inventory and budget. -/
theorem standalone (i : Nat) (v : Bool) (t : Clock Unit) (h : Installed.Host) (n : Nat) :
    Agree (compare env (answer true) (answer true)) n
      ⟨.active (body (answer true) i v),t,h⟩ ⟨.active (body (answer false) i v),t,h⟩ := by
  apply agree_iff.mpr
  intro ls limit
  clear limit
  induction ls generalizing h with
  | nil => rfl
  | cons l ls ih =>
    cases l with
    | save => exact blocked i v t h ls
    | io e =>
      cases e with
      | host e =>
        simp only [execute,advance]
        cases Installed.observe env.loans h (.host e) with
        | none => rfl
        | some j => exact ih j
      | poll => rfl
    | _ => rfl

/-- The handler answers locally. Three silent reductions expose the
    difference, even at budget zero and with no gate approval. -/
theorem intercepted : ¬ Local env (answer true) (answer false) 0 := by
  intro same
  let Z : Port Bool := ⟨requests,fun _ => True,idle⟩
  have ok : env.safe Z ⟨.active (.handle 0 (call 0 false)),clock,owner⟩ :=
    ⟨trivial,idle,Physical.start (s := idle) (by simp [Sequence.State.WF,idle])
      (by simp [Installed.fits,idle]),.handle (.call (.lit (A := fun _ => True) trivial)
        (fun _ _ => ⟨trivial,rfl,.refl _,rfl,rfl⟩)) (.refl _)⟩
  have eq := agree_iff.mp (same 0 false [.handler 0] clock owner Z ok)
    [.silent,.silent,.silent] (Nat.le_refl 0)
  change some (Relational.Observation.returned true,clock,owner) =
    some (Relational.Observation.returned false,clock,owner) at eq
  cases eq

theorem unsafe_at_zero :
    ¬ Workers env (fun Q => ∃ b, Q = answer b) 0 := by
  intro all
  have tables : ∀ Q, (∃ b, Q = answer b) → Table none env.api (answer true) Q := by
    rintro _ ⟨b,rfl⟩
    exact ⟨(checked b).guarded,rfl,rfl,rfl⟩
  exact intercepted ((workers_iff tables ⟨true,rfl⟩).mp all _ ⟨false,rfl⟩)

/-- A reply can hand off to another method. One version branches on
    the bit before asking, the other binds it and asks once. -/
private def ask (compact : Bool) (i : Nat) : Term Bool :=
  if compact then .bind (.ret (.var 0)) (.perform (.user i) (.var 0))
  else .branch id (.var 0) (.perform (.user i) (.lit true)) (.perform (.user i) (.lit false))

def exchange (compact : Bool) : Program Bool :=
  { service id with
    code := fun i => .bind (ask compact i)
      (.branch id (.var 0) (.call (fun _ => (i+1)%2) (.lit false)) (.ret (.var 0))) }

theorem exchange_checked (s : Sequence.State) (b : Bool) : Checked (api s) (exchange b) := by
  have old := Joint.Dispatch.checked s
  refine ⟨?_,old.handler,old.pureValue,old.reply⟩
  intro i
  refine .bind (A := fun _ => True) ?_ (.branch (.var rfl)
    (.call (.lit (A := fun _ => True) trivial) (fun _ _ => ⟨trivial,rfl,.refl _,rfl,rfl⟩))
    (.ret (.var rfl)))
  cases b with
  | false =>
    exact .branch (.var rfl) (.perform (.lit trivial) ⟨i,rfl⟩)
      (.perform (.lit trivial) ⟨i,rfl⟩)
  | true => exact .bind (.ret (.var rfl)) (.perform (.var rfl) ⟨i,rfl⟩)

theorem different_shape : ¬ Joint.Update (api s) (exchange false) (exchange true) := by
  intro change
  rcases change.code 0 with eq | pair
  · cases eq
  · cases pair with | bind heads _ => cases heads

def versions (Q : Program Bool) := ∃ b, Q = exchange b

/-- Even the two mutually recursive entries can change independently. -/
theorem independent {W : Type} (E : Environment Bool W) (contract : E.api = api s) (n : Nat) :
    Workers E (Mix (exchange false) versions) n := by
  have tables : ∀ Q, versions Q → Table none E.api (exchange false) Q := by
    rintro _ ⟨b,rfl⟩
    rw [contract]
    exact ⟨(exchange_checked s b).guarded,rfl,rfl,rfl⟩
  apply (composition tables ⟨false,rfl⟩).mpr
  apply switches tables
  rintro _ ⟨b,rfl⟩
  apply of_inspection
  intro i v
  cases b <;> cases v <;> rfl

end Koto.Kernel.Replacement.Interception
