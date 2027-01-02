import Proof.SourceTransfer

/-! Distinguishing tests at formation, instantiation and execution. -/
namespace Koto.SourceType.Calls
open RecursiveFunctions (Term SourceRun TargetRun Value erase)
open RecursiveFunctions.Usage.Mode
open LexicalOwnership (Schema)

def rows : Rows := fun i => i == 0
def closed : Context := fun _ => none
def fd := handle .fd
def unit := Ty.base .unit
def wait (t : Ty) := Ty.two (.suspension false 0) unit t
def loopType := Ty.mu (.arrow unit (wait (.var 0)))
def bounded := Ty.one .dispatcher (.var 0)
def identity := Ty.arrow (.var 0) (.var 0)
def poly (f : Ty) := Expr.tabs f (.lam (.var 0) (.var 0))
def plain := poly (.base .unbounded)

theorem forms :
    classify rows loopType closed = some (.value unrestricted) ∧
    classify rows (.mu (wait (.var 0))) closed = some (.value affine) ∧
    classify rows (.mu (wait (.arrow (.var 0) unit))) closed = none ∧
    classify rows (.all (.var 0)) closed = none ∧
    classify rows (.one .outcome fd) closed = none ∧
    classify rows (.two .view fd unit) closed = none ∧
    classify rows (.two .view unit fd) closed = some (.value linear) ∧
    classify rows (.two (.suspension false 1) unit fd) closed = none := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem recursive :
    Convert rows closed loopType (.arrow unit (wait loopType)) ∧
    Convert rows closed loopType (.arrow unit (wait (.arrow unit (wait loopType)))) ∧
    loopType.shape = RecursiveFunctions.Ty.arr .unit .unit := by
  have ok : Forms rows closed loopType (.value unrestricted) := (formed ..).mp forms.1
  have unroll : Convert rows closed loopType (.arrow unit (wait loopType)) :=
    Convert.expand ok
  exact ⟨unroll,unroll.trans (.two .refl (.two .refl unroll)),rfl⟩

/-- Substitute a descriptor inside a quantified recursive suspension.
    Only index two denotes the outside argument. -/
theorem nested :
    let t := Ty.all (.mu (wait (.two .prod (.var 2) (.two .sum (.var 1) (.var 0)))))
    t.inst fd = Ty.all (.mu (wait (.two .prod fd (.two .sum (.var 1) (.var 0))))) ∧
    Forms rows closed (t.inst fd) (.value affine) := by
  exact ⟨rfl,(formed ..).mp rfl⟩

theorem id_type (Γ : List Ty) (δ : Facts) (f : Ty)
    (bound : ∀ u, Forms rows (push u closed) f .family) :
    Has rows closed δ Γ (poly f) (.quant f identity) := by
  have variableType (u) : Forms rows (push u closed) (.var 0) (.value u) := rfl
  have ok : Forms rows closed (.quant f identity) (.value unrestricted) := by
    rw [Forms]
    refine ⟨⟨linear,bound _,(variableType _).arr (variableType _)⟩,?_⟩
    intro u g _ h
    cases h.unique ((variableType u).arr (variableType u))
    rfl
  exact .tabs .lam ok fun u _ =>
    .lam (variableType u) (fun _ => rfl) (.var rfl (variableType u))

theorem needs_evidence :
    Has rows closed [] [] (poly bounded) (.quant bounded identity) ∧
    Admits rows closed bounded identity linear ∧
    ¬ Meets rows closed [] fd (bounded.inst fd) := by
  have base : Forms rows (push linear closed) (.var 0) (.value linear) := rfl
  exact ⟨id_type _ _ _ (fun _ => (formed ..).mp rfl),
    ⟨(formed ..).mp rfl,_,base.arr base⟩,Meets.requires_fact (by decide)⟩

/-- Erasure alone cannot validate family membership. -/
theorem rejected :
    (Expr.inst plain fd).raw = (Expr.inst (poly bounded) fd).raw ∧
    ¬ ∃ t, Has rows closed [] [] (.inst (poly bounded) fd) t := by
  refine ⟨rfl,?_⟩
  rintro ⟨_,h⟩
  exact needs_evidence.2.2 (h.membership rfl)

/-- Supplying the exact bound also works after unfolding the argument type. -/
theorem with_evidence :
    let facts := [(loopType,bounded.inst loopType)]
    Has rows closed facts [] (.inst (poly bounded) loopType) (.arrow loopType loopType) ∧
    Has rows closed facts [] (.inst (poly bounded) loopType) (.arrow (.arrow unit (wait loopType)) loopType) := by
  intro facts
  have arg : Forms rows closed loopType (.value unrestricted) := (formed ..).mp forms.1
  have id : Has rows closed facts [] (.inst (poly bounded) loopType) (.arrow loopType loopType) :=
    .inst (id_type _ _ bounded (fun _ => (formed ..).mp rfl)) arg
      ⟨(formed ..).mp rfl,_,(Forms.arr (u := unrestricted) (v := unrestricted) rfl rfl)⟩
      (.given (.head _))
  exact ⟨id,.conv id (.two recursive.1 .refl)⟩

def schema : Schema := [(1,.buffer),(3,.fd),(0,.fd)]
def pass := Expr.app (.inst plain fd) (.var 2)
def loop := Expr.recFun fd (.app (.var 1) (.var 0))
def spin := Expr.app loop (.var 2)

theorem pass_checked : Checked rows closed [] (handles schema) pass fd := by
  have arg : Forms rows closed fd (.value linear) := rfl
  have id : Has rows closed [] (handles schema) (.inst plain fd) (.arrow fd fd) :=
    .inst (id_type _ _ (.base .unbounded) fun _ => rfl) arg
      ⟨rfl,_,Forms.arr (u := linear) (v := linear) rfl rfl⟩ .any
  refine ⟨.app id (.var rfl arg),?_⟩
  intro i _
  change RecursiveFunctions.Usage.mark i 2 ≠ .shared
  unfold RecursiveFunctions.Usage.mark; split <;> decide

theorem pass_returns : PathOf 1 pass (.var 2) ∧
    TargetRun 1 (erase pass.raw) (.var 2) ∧ predict schema pass = some 2 := by
  have first : Reduces pass (.app (.lam fd (.var 0)) (.var 2)) :=
    .fn (.typeBeta .lam)
  have next : Reduces (.app (.lam fd (.var 0)) (.var 2)) (.var 2) := .beta .var
  have run : PathOf 1 pass (.var 2) :=
    .cons first (.fn (.typeBeta .lam)) (.cons next (.beta .var) .nil)
  exact ⟨run,(pass_checked.exact run).2.1,rfl⟩

/-- A reusable closure can be typed after dropping its demand check.
    It cannot enter the checked language. -/
theorem capture_rejected :
    Has rows closed [] (handles schema) (.lam unit (.var 3)) (.arrow unit fd) ∧
    ¬ ∃ t, Checked rows closed [] (handles schema) (.lam unit (.var 3)) t := by
  refine ⟨.lam (u := unrestricted) rfl (by simp [Parameter]) (.var (u := linear) rfl rfl),?_⟩
  rintro ⟨_,h⟩
  exact h.room 2 (owns_slot (x := 0) (k := .fd) rfl) rfl

theorem repeated_or_forged :
    ¬ Room rows closed (handles schema) (.app (.var 2) (.var 2)) ∧
    ¬ Has rows closed [] [] .unit fd := by
  have owned : Owner rows closed (handles schema) 2 := owns_slot (x := 0) (k := .fd) rfl
  refine ⟨fun h => h 2 owned rfl,?_⟩
  intro d
  cases (d.no_fabrication .nil .unit : Class.value linear = .value unrestricted)

theorem divergent :
    Checked rows closed [] (handles schema) spin fd ∧ predict schema spin = some 2 ∧
    (∀ n, TargetRun n (erase spin.raw) (erase spin.raw)) ∧
    ¬ ∃ n v, TargetRun n (erase spin.raw) v ∧ Value v := by
  have arg : Forms rows closed fd (.value linear) := rfl
  have loop : Has rows closed [] (handles schema) loop (.arrow fd fd) :=
    .recFun arg (by intro; rfl) (.app (.var rfl (arg.arr arg)) (.var rfl arg))
  have step : RecursiveFunctions.Step (erase spin.raw) (erase spin.raw) :=
    RecursiveFunctions.loop_unfold .var
  refine ⟨⟨.app loop (.var rfl arg),?_⟩,rfl,?_,?_⟩
  · intro i _
    change RecursiveFunctions.Usage.mark i 2 ≠ .shared
    unfold RecursiveFunctions.Usage.mark; split <;> decide
  · intro n
    induction n with
    | zero => exact .nil
    | succ _ ih => exact .cons step ih
  · rintro ⟨n,v,run,val⟩
    generalize eq : erase spin.raw = e at run
    induction run with
    | nil => exact val.no_step (eq ▸ step)
    | cons first _ ih => exact ih val (RecursiveFunctions.deterministic (eq ▸ step) first)

end Koto.SourceType.Calls
