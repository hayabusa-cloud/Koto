import Proof.SourceArguments

/-! Insert a source call under any sequence of typed bind and handler
    frames. The same named owner, clock, and caller survive every
    internal call step. The outer history may subsequently perform I/O,
    save a question, or reject a proposed input. -/
namespace Koto.SourceType
open Kernel (Interface Arguments Port Assign Label Gate Clock)
open RecursiveFunctions (Term Value SourceRun)
open SourceEntry (Wrapper Body Contract Definitions Derive surround Config History
  Source WellFormed Inputs Linked Start)
open LexicalOwnership (Schema shape names)
open RecursiveFunctions.Usage.Mode

/-- Read the type of a hole from the inside out. -/
inductive Frames (I : Interface V) (Γ : Kernel.Context V) :
    Port V → List (Wrapper V) → Port V → Prop where
  | nil : Frames I Γ X [] X
  | bind : Frames I Γ X ks Y → Derive I (Y.result::Γ) Y.finish q Z →
      Frames I Γ X (.bind q::ks) (SourceEntry.seq Y Z)
  | handle : Frames I Γ X ks Y → Kernel.Sub Y.effects (I.region h).inside.effects →
      Y.result = (I.region h).inside.result → Y.finish = (I.region h).inside.finish →
      Frames I Γ X (.handle h::ks) (I.region h).outside

variable {C A V W : Type} {rows : Rows} {Ξ : Context} {δ : Facts} {Γ : Kernel.Context V}
  {Δ : List Ty} {e z : Expr} {t : Ty} {xs : Arguments V} {I : Interface V}
  {D : Definitions V} {Y Z : Port V} {ks : List (Wrapper V)}
  {g : Gate V W} {ambient : W → Prop} {u : Inputs V W}
  {src : Source C A V k} {s out : Schema} {slots : Installed.Slots} {loans : Lifetime.Loans}

theorem Frames.apply (h : Frames I Γ Y ks Z) (d : Derive I Γ st p Y) :
    Derive I Γ st (surround ks p) Z := by
  induction h with
  | nil => exact d
  | bind _ next ih => exact .bind ih next
  | handle _ sub eq finish ih => exact .handle ih sub eq finish

theorem Frames.iff : Derive I Γ st (surround ks p) Z ↔
    ∃ X, Derive I Γ st p X ∧ Frames I Γ X ks Z := by
  refine ⟨?_,fun ⟨_,d,h⟩ => h.apply d⟩
  induction ks generalizing Z with
  | nil => exact fun d => ⟨_,d,.nil⟩
  | cons w ks ih =>
    intro d
    cases w with
    | bind =>
      cases d with
      | bind inner q =>
        obtain ⟨_,p,k⟩ := ih inner
        exact ⟨_,p,.bind k q⟩
    | handle =>
      cases d with
      | handle inner sub eq stop =>
        obtain ⟨_,p,k⟩ := ih inner
        exact ⟨_,p,.handle k sub eq stop⟩

structure Invocation (rows : Rows) (Ξ : Context) (δ : Facts) (I : Interface V)
    (Γ : Kernel.Context V) (s : Schema) (session : Option Sequence.Session)
    (src : Source C A V k) (out : Schema) (Z : Port V) (Δ : List Ty)
    (e : Expr) (xs : Arguments V) (t : Ty) : Prop where
  argument : SourceEntry.Use s src.argument out
  inspection : SourceEntry.Reads src.inspect
  site : src.body = .eval e.raw xs t.shape
  code : Has rows Ξ δ Δ e t
  inputs : Actual rows Ξ δ (src.sort::Γ) xs Δ
  frames : Frames I (src.sort::Γ) ⟨SourceEntry.empty,I.eval t.shape,⟨[],session⟩⟩ src.frames Z
  exit : Z.finish.owned = []

theorem Invocation.judgment (h : Invocation rows Ξ δ I Γ s session src out Z Δ e xs t) :
    SourceEntry.Judgment I Γ s session src out Z :=
  .letOwner h.argument h.inspection (by rw [h.site]; exact h.frames.apply (h.inputs.elaborate h.code)) h.exit

/-- A context in which the lexical argument and the projections have
    been supplied, with the release still outside every frame. -/
def inside (src : Source C A V k) (u : Inputs V W) (a : Start A V W) (p : Body V) :
    Config V W :=
  let ks := src.frames.map (fun
    | .bind q => Wrapper.bind (q.sub (Kernel.under (src.close u.values a.observations)))
    | .handle h => .handle h)
  ⟨.active (.bind (surround ks p) (.action (.release a.owner))),u.clock,⟨a.inventory,{}⟩⟩

theorem initial {e : Term} (site : src.body = .eval e xs t.shape) (u : Inputs V W) (a : Start A V W) :
    SourceEntry.start src u a =
    inside src u a (.eval e (xs.sub (src.close u.values a.observations)) t.shape) := by
  simp only [SourceEntry.start,inside,site]
  induction src.frames with
  | nil => rfl
  | cons w ks ih =>
    cases w <;> simp_all only [surround,Body.sub,List.map,Config.mk.injEq,
      SourceEntry.Control.active.injEq,Body.bind.injEq,and_true]

theorem contextual (ks : List (Wrapper V)) (h : Contract I D p q) :
    Contract I D (surround ks p) (surround ks q) := by
  induction ks with
  | nil => exact h
  | cons w _ ih => cases w with
    | bind => exact .bind ih
    | handle => exact .handle ih

theorem trace {e z : Term} (src : Source C A V k) (u : Inputs V W) (a : Start A V W)
    (read : xs.close e = some z) (steps : SourceRun n z v) (val : Value v) :
    ∃ ls : List (Label V W), (∀ l ∈ ls, l = .silent) ∧
      History I D g loans (inside src u a (.eval e xs t.shape)) ls
        (inside src u a (.pure (.lit (D.pureValue v)) (I.eval t.shape))) := by
  induction steps generalizing xs e with
  | nil =>
    exact ⟨[.silent],by simp,.cons (.contract (.bind (contextual _ (.result read val)))) .nil⟩
  | @cons c z m n v step tail ih =>
    obtain ⟨ls,silent,run⟩ := ih (xs := .nil) (e := m) rfl val
    exact ⟨.silent::ls,by simpa using silent,
      .cons (.contract (.bind (contextual _ (.eval read step.step)))) run⟩

/-- The source judgment determines the caller and the executable node.
    A returning erased computation supplies the same unrestricted value
    to the continuation, with all its execution obligations intact.
    The initial correspondence also applies to diverging computations. -/
theorem Invocation.sound (d : Invocation rows Ξ δ I Γ s session src out Z Δ e xs t)
    (wf : WellFormed I D) (supply : SourceEntry.Supplies Γ s slots u)
    (gate : g.Valid I ambient) (world : ambient u.clock.world) (loans : Lifetime.Loans) :
    ∃ a, ∃ z : Expr, (∀ b, SourceEntry.Enter s src u b ↔ b = a) ∧
      shape a.caller = out ++ shape u.frame ∧ (names a.caller).Nodup ∧
      Linked I D g ambient slots loans Z a (SourceEntry.start src u a) ∧
      (xs.sub (src.close u.values a.observations)).close e.raw = some z.raw ∧ Has rows Ξ δ [] z t ∧
      (∀ n y, RecursiveFunctions.TargetRun n (RecursiveFunctions.erase z.raw) y → Value y →
        ∃ v ls, PathOf n z v ∧ Val v ∧ RecursiveFunctions.erase v.raw = y ∧
          Has rows Ξ δ [] v t ∧ Forms rows Ξ t (.value unrestricted) ∧
          (∀ l ∈ ls, l = Kernel.Label.silent) ∧
          let endOfCall := inside src u a (.pure (.lit (D.pureValue v.raw)) (I.eval t.shape))
          Kernel.execute D.lower g loans a.node ls = some endOfCall.lower ∧
          Linked I D g ambient slots loans Z a endOfCall) := by
  obtain ⟨a,unique,shape,nodup,_,start,linked⟩ :=
    SourceEntry.soundness loans d.judgment wf supply gate world
  have actual := d.inputs.sub (SourceEntry.close_typed (e := src) supply.ordinary a.observations)
  obtain ⟨z,read,typed⟩ := actual.close d.code
  refine ⟨a,z,unique,shape,nodup,linked,read,typed,?_⟩
  intro n y run val
  obtain ⟨v,steps,vv,rfl⟩ := (RecursiveFunctions.returns_exact typed.typed).mp ⟨run,val⟩
  obtain ⟨w,path,rfl⟩ := path_iff.mp steps
  obtain ⟨ls,silent,history⟩ :=
    trace (t := t) (I := I.frame a.inventory) (D := D) (loans := loans) (g := g) src u a read steps vv
  rw [← initial d.site] at history
  refine ⟨w,ls,path,vv,rfl,(typed.empty.run path).1.derivation,
    typed.no_fabrication path vv,silent,?_,linked.after wf gate history⟩
  rw [← start]
  exact (linked.accepts _ _).mpr ⟨_,history,rfl⟩

end Koto.SourceType
