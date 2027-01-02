import SourceCallsData
import SourceInference

/-! Specializing data without erasing divergent calls. -/
namespace Koto.SourceData
variable {Γ Δ Ω : Scope} {e : Term} {a t : Ty} {i : Nat}


namespace Cross
open SourceType (Expr PathOf Reduces Forms)
open SourceType.Calls (rows closed schema id_type receive supplied supplies)
open SourceEntry.Checks (definitions)
open RecursiveFunctions (erase TargetRun)
open CloseCut (Timing port signature gate loans)
open Kernel (Depth)

def payload := Ty.sum (.token .fd) (.token .fd)
def arg := Term.inl (.var 2)
def tail := Term.casesOf (.var 0) (.var 0) (.var 0)
def pass := Expr.app (.inst SourceType.Calls.plain payload.source) (.var 0)
def loop := Expr.recFun payload.source (.app (.var 1) (.var 0))
def spin := Expr.app loop (.var 0)
def runWith (f : Expr) := Program.call arg f (.ground tail)
def program := Program.branch (.var 3) (runWith pass) (runWith spin)

theorem payload_type : Forms rows closed payload.source (.value .linear) :=
  formation payload

theorem accepted : Call rows closed [] payload pass := by
  have fn : SourceType.Has rows closed [] [payload.source] (.inst SourceType.Calls.plain payload.source)
      (.arrow payload.source payload.source) :=
    .inst (id_type _ _ (.base .unbounded) fun _ => rfl) payload_type
      ⟨rfl,_,Forms.arr (u := .linear) (v := .linear) rfl rfl⟩ .any
  refine ⟨rfl,fun _ => rfl,.app fn (.var rfl payload_type),?_⟩
  intro j _
  change RecursiveFunctions.Usage.mark j 0 ≠ .shared
  unfold RecursiveFunctions.Usage.mark
  split <;> decide

theorem looping : Call rows closed [] payload spin := by
  have fn : SourceType.Has rows closed [] [payload.source] loop
      (.arrow payload.source payload.source) :=
    .recFun payload_type (fun _ => rfl)
      (.app (.var rfl (payload_type.arr payload_type)) (.var rfl payload_type))
  refine ⟨rfl,fun _ => rfl,.app fn (.var rfl payload_type),?_⟩
  intro j _
  change RecursiveFunctions.Usage.mark j 0 ≠ .shared
  unfold RecursiveFunctions.Usage.mark
  split <;> decide

theorem checked : Derive rows closed [] (inputs schema 1) program Test.fd Test.caller := by
  have arm {f} (ok : Call rows closed [] payload f) :
      Derive rows closed [] (inputs schema 1) (runWith f) Test.fd Test.caller := by
    have read : Has (inputs schema 1) arg payload Test.caller :=
      sound (s := (Test.fd,())) rfl
    have unpack : Has (some payload :: Test.caller) tail Test.fd (none :: Test.caller) :=
      sound (s := ((),(),())) rfl
    exact .call read ok (.ground unpack)
  exact .branch (sound (s := ()) rfl) (arm accepted) (arm looping)

theorem returns : Finished [erase pass.raw] 1 := by
  have first : Reduces pass (.app (.lam payload.source (.var 0)) (.var 0)) :=
    .fn (.typeBeta .lam)
  have next : Reduces (.app (.lam payload.source (.var 0)) (.var 0)) (.var 0) :=
    .beta .var
  have path : PathOf 1 pass (.var 0) :=
    .cons first (.fn (.typeBeta .lam)) (.cons next (.beta .var) .nil)
  exact .next (accepted.done.mpr path) .nil

theorem never (n : Nat) : ¬ Finished [erase spin.raw] n := by
  have step : RecursiveFunctions.Step (erase spin.raw) (erase spin.raw) :=
    RecursiveFunctions.loop_unfold .var
  have no (j : Nat) : ¬ Done (erase spin.raw) j := by
    rintro ⟨w,run,val⟩
    generalize eq : erase spin.raw = y at run
    induction run with
    | nil => exact val.no_step (eq ▸ step)
    | cons first _ ih => exact ih val (RecursiveFunctions.deterministic (eq ▸ step) first)
  intro finish
  cases finish with
  | next done _ => exact no _ done

/-- An identical data projection has two different handoff behaviors.
    Even though both argument types are inhabited, the second branch
    cannot trigger the release protocol at any call count. -/
theorem delivery (i : Timing) (m : Depth) (b : Bool) :
    let q := receive i b
    let a := q.enter schema supplied .fd 0 2
    (∀ x, Begins program schema supplied [true] q .fd 1 x ↔ x = a) ∧
    SourceEntry.Linked (signature i) (SourceEntry.Checks.declarations m)
      gate (fun _ => True) CloseCut.slots loans (port i) a
        (SourceEntry.start (q.atName .fd 0) supplied a) ∧
    ∀ count x, ¬ Begins program schema supplied [false] q .fd count x := by
  intro q a
  have good : gate.Valid (signature i) (fun _ => True) := ⟨by intros; trivial,by intros; trivial⟩
  have contextProof := SourceType.Calls.transfer i b SourceType.Calls.pass_checked
  obtain ⟨j,x,hit,chosen,visit⟩ := checked.execution (q := q) (slots := CloseCut.slots)
    contextProof.inspection contextProof.body contextProof.exit (definitions m i) good loans
  have key : pick schema 1 program.data = some ⟨.fd,0⟩ := rfl
  cases Option.some.inj (key.symm.trans chosen)
  have nd : schema.Nodup := by decide
  obtain ⟨hj,eq⟩ := List.getElem?_eq_some_iff.mp hit
  have pos : j = 2 := (nd.getElem_inj (hi := hj) (j := 2) (hj := by decide)).mp eq
  subst j
  obtain ⟨ls,left,_,ok,linked⟩ := visit supplies trivial [true] rfl
  obtain ⟨rs,right,_,blocked,_⟩ := visit supplies trivial [false] rfl
  have l : ls = [erase pass.raw] := Option.some.inj left.symm
  have r : rs = [erase spin.raw] := Option.some.inj right.symm
  subst ls rs
  have run : Begins program schema supplied [true] q .fd 1 a := (ok 1 a).mpr ⟨returns,rfl⟩
  exact ⟨fun x => (ok 1 x).trans (and_iff_right returns),(linked 1 a run).2,
    fun n x h => never n ((blocked n x).mp h).1⟩

end Cross

#koto_audit Cross.payload_type
#koto_audit Cross.accepted
#koto_audit Cross.looping
#koto_audit Cross.checked
#koto_audit Cross.returns
#koto_audit Cross.never
#koto_audit Cross.delivery

end Koto.SourceData
