import Proof.SourceCalls
import Proof.SourceExamples

/-! Two descriptors and a registered buffer. An indirect call passes
    the second descriptor into both placements of the close. -/
namespace Koto.SourceType.Calls
open CloseCut (Timing signature port clock gate slots loans moved rest question schedule untilClose)
open SourceEntry (Inputs Linked History Start)
open SourceEntry.Checks (declarations definitions)
open Kernel (Depth Node)
open RecursiveFunctions (erase)

def receive (i : Timing) (v : Bool) : Consumer Bool Bool Bool :=
  ⟨id,question v,fun xs => xs.headD false,SourceEntry.Checks.request i,[.handle 0]⟩

def supplied : Inputs Bool Unit := ⟨fun _ x => x,[],fun i => .var i,clock⟩

theorem supplies : SourceEntry.Supplies [] schema slots supplied :=
  ⟨by simp [Kernel.Assign],by decide,by decide,by
    change Installed.fits slots (rest ++ [moved])
    have ok : Installed.fits slots (moved::rest) := Installed.fits_of_distinct (by decide)
    exact fun r mem => ok r (by simpa [or_comm] using mem)⟩

theorem transfer (i : Timing) (v : Bool) (h : Checked rows closed [] (handles schema) e fd) :
    Transfer rows closed [] (signature i) [] schema (some .end) .fd e (receive i v) (port i) := by
  cases SourceEntry.Checks.judgment i v with
  | letOwner _ inspection body endState => exact ⟨h,inspection,body,endState⟩

theorem both (m : Depth) (i : Timing) (v : Bool) :
    let q := receive i v
    let a := q.enter schema supplied .fd 0 2
    let first := SourceEntry.start (q.atName .fd 0) supplied a
    let final : Node Bool Unit :=
      ⟨.active (.ret (.lit true)),clock,⟨rest,{ retired := [moved] }⟩⟩
    let runs := History ((signature i).frame a.inventory) (declarations m) gate loans first
    (∀ b, Starts q schema supplied .fd pass 1 b ↔ b = a) ∧
    a.owner = moved ∧ a.caller = [(1,⟨.buffer,1⟩),(3,⟨.fd,3⟩)] ∧
    (∃ z, runs (schedule m i) z ∧ z.lower = final ∧
      Linked (signature i) (declarations m) gate (fun _ => True) slots loans (port i) a z) ∧
    ¬ ∃ z, runs (untilClose i ++ [.io (.poll (.release moved) ⟨⟨0,.ok⟩,true⟩)]) z := by
  intro q a first final runs
  have good : gate.Valid (signature i) (fun _ => True) :=
    ⟨by intros; trivial,by intros; trivial⟩
  have t := transfer i v pass_checked
  obtain ⟨_,lower,ok⟩ :=
    t.ready (definitions m i) supplies good trivial loans (i := 2) (x := 0) rfl
  have eq : a.node = CloseCut.first i v := by cases i <;> rfl
  obtain ⟨ran,refuse⟩ := CloseCut.exercise m i v
  have exec := lower.trans eq
  obtain ⟨z,steps,last⟩ := (ok.accepts (schedule m i) final).mp (by rw [exec]; exact ran)
  refine ⟨?_,rfl,rfl,⟨z,steps,last,ok.after (definitions m i) good steps⟩,
    (ok.rejects _).mp (by rw [exec]; exact refuse)⟩
  intro b
  rw [t.starts supplies]
  constructor
  · rintro ⟨_,j,x,p,h,rfl⟩
    cases Option.some.inj (pass_returns.2.2.symm.trans p)
    cases Option.some.inj ((show schema[2]? = some (0,.fd) from rfl).symm.trans h)
    rfl
  · rintro rfl
    exact ⟨⟨_,pass_returns.2.1,.var⟩,2,0,rfl,rfl,rfl⟩

theorem no_early_delivery (i : Timing) (v : Bool) :
    predict schema spin = predict schema pass ∧
      ∀ n b, ¬ Starts (receive i v) schema supplied .fd spin n b := by
  refine ⟨rfl,?_⟩
  intro n b h
  have start := ((transfer i v divergent.1).starts supplies).mp h
  exact divergent.2.2.2 ⟨n,start.1⟩

/-- A guard answer supplies a typed, reusable callback. One answer
    inserts a second identity call. The source checks each projection
    even when only one of them is exercised. -/
def callback (b : Bool) : Expr :=
  if b then .lam unit (.var 0)
  else .lam unit (.app (.lam unit (.var 0)) (.var 0))

def args (b : Bool) : Kernel.Arguments Bool :=
  .cons (.lit b) (fun x => (callback x).raw) .nil

def useCallback := Expr.app (.var 0) .unit

theorem callback_checked (b : Bool) :
    Actual rows closed [] [] (args b) [.arrow unit unit] ∧
    Has rows closed [] [.arrow unit unit] useCallback unit := by
  have ok : Forms rows closed unit (.value .unrestricted) := rfl
  have p (e : Expr) : Parameter .unrestricted e := by simp [Parameter]
  refine ⟨.cons (A := CloseCut.bit) (.lit trivial) (ok.arr ok) ?_ .nil,
    .app (.var rfl (ok.arr ok)) .unit⟩
  intro x _
  cases x with
  | true => exact ⟨callback true,rfl,.lam,.lam ok (p _) (.var rfl ok)⟩
  | false => exact ⟨callback false,rfl,.lam,.lam ok (p _)
      (.app (.lam ok (p _) (.var rfl ok)) (.var rfl ok))⟩

theorem callback_step (b : Bool) (D : SourceEntry.Definitions Bool) (i : Timing) :
    let body : RecursiveFunctions.Term := if b then .unit else .app (.lam (.var 0)) .unit
    SourceEntry.Contract (signature i) D (.eval useCallback.raw (args b) unit.shape)
      (.eval body .nil unit.shape) ∧
      ∃ w : Expr, w.raw = body ∧ Has rows closed [] [] w unit := by
  intro body
  obtain ⟨actual,code⟩ := callback_checked b
  have step : RecursiveFunctions.Step (Expr.app (callback b) .unit).raw body := by
    cases b <;> exact .beta .unit
  have red : SourceEntry.Contract (signature i) D (.eval useCallback.raw (args b) unit.shape)
      (.eval body .nil unit.shape) := .eval rfl step
  obtain ⟨_,_,_,_,casesOf⟩ := actual.contract code (signature i) D
  refine ⟨red,?_⟩
  rcases (casesOf _).mp red with ⟨w,_,typed,eq⟩ | ⟨_,_,eq⟩
  · exact ⟨w,(SourceEntry.Body.eval.inj eq).1.symm,typed⟩
  · contradiction

end Koto.SourceType.Calls
