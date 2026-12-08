import Proof.PureCode

/-! Strict evaluation contexts for a pure body suspended at a role call.
    Only values may replace free variables during source evaluation. -/
namespace Koto.RecursiveFunctions.Usage.Roles

inductive Frame where
  | function (arg : Term)
  | argument (fn : Term) (ready : Value fn)
  | typeArgument

def Frame.plug : Frame → Term → Term
  | .function arg, e => .app e arg
  | .argument fn _, e => .app fn e
  | .typeArgument, e => .inst e

abbrev Stack := List Frame

/-- Frames are stored outermost first. -/
def plug : Stack → Term → Term
  | [], e => e
  | f::fs, e => f.plug (plug fs e)

private theorem Frame.move (f : Frame) (step : Move c e z) : Move c (f.plug e) (f.plug z) := by
  cases f with
  | function => exact .fn step
  | argument _ v => exact .arg v step
  | typeArgument => exact .typeFn step

theorem liftRun (fs : Stack) (run : SourceRun n e z) : SourceRun n (plug fs e) (plug fs z) := by
  have liftStep {c e z} (s : Move c e z) : Move c (plug fs e) (plug fs z) := by
    induction fs with
    | nil => exact s
    | cons f _ ih => exact f.move ih
  induction run with
  | nil => exact .nil
  | cons step _ ih => exact .cons (liftStep step) ih

private theorem frame_split (f : Frame) (whole : SourceRun n (f.plug e) y) (v : Value y) :
    ∃ a x b, SourceRun a e x ∧ Value x ∧ SourceRun b (f.plug x) y ∧ n = a+b := by
  generalize eq : f.plug e = start at whole
  induction whole generalizing e with
  | nil => cases f <;> cases eq <;> cases v
  | @cons c start mid remaining z st tail ih =>
    by_cases ready : Value e
    · exact ⟨0,e,_,.nil,ready,eq ▸ SourceRun.cons st tail,by omega⟩
    · have inner : ∃ z, Move c e z ∧ mid = f.plug z := by
        cases f <;> cases eq <;> cases st <;>
          first | exact ⟨_,by assumption,rfl⟩ | contradiction |
            solve_by_elim [False.elim,Value.no_step,Move.step,Value.lam,Value.recFun,Value.tabs]
      obtain ⟨_,step,rfl⟩ := inner
      obtain ⟨a,x,b,head,done,after,cost⟩ := ih v rfl
      exact ⟨_,x,b,.cons step head,done,after,by omega⟩

theorem splitRun (fs : Stack) (whole : SourceRun n (plug fs e) y) (done : Value y) :
    ∃ a x b, SourceRun a e x ∧ Value x ∧ SourceRun b (plug fs x) y ∧ n = a+b := by
  induction fs generalizing n y with
  | nil => exact ⟨_,y,0,whole,done,.nil,by omega⟩
  | cons f fs ih =>
    obtain ⟨a,v,b,inside,ready,after,cost⟩ := frame_split f whole done
    obtain ⟨c,x,d,head,vx,tail,sum⟩ := ih inside ready
    exact ⟨c,x,_,head,vx,(liftRun [f] tail).append after,by omega⟩

theorem cancel (first : SourceRun a e m) (whole : SourceRun n e y) (v : Value y) :
    ∃ b, SourceRun b m y ∧ n = a+b := by
  induction first generalizing n with
  | nil => exact ⟨_,whole,by omega⟩
  | cons step _ ih =>
    cases whole with
    | nil => exact False.elim (v.no_step step.step)
    | cons other rest =>
      obtain ⟨rfl,rfl⟩ := move_unique step other
      obtain ⟨_,tail,total⟩ := ih rest
      exact ⟨_,tail,by omega⟩

theorem uniqueReturn (h : SourceRun a e x) (vx : Value x) (g : SourceRun b e y) (vy : Value y) :
    a = b ∧ x = y := by
  obtain ⟨_,tail,eq⟩ := cancel h g vy
  cases tail with
  | nil => exact ⟨by omega,rfl⟩
  | cons step _ => exact False.elim (vx.no_step step.step)

def Frame.sub (s : Nat → Term) (vs : ∀ i, Value (s i)) : Frame → Frame
  | .function e => .function (e.sub s)
  | .argument f v => .argument (f.sub s) (v.sub vs)
  | .typeArgument => .typeArgument

theorem plug_sub (fs : Stack) (e) (vs : ∀ i, Value (s i)) :
    (plug fs e).sub s = plug (fs.map (Frame.sub s vs)) (e.sub s) := by
  induction fs with
  | nil => rfl
  | cons f fs ih => cases f <;> simp [plug,Frame.plug,Frame.sub,ih,Term.sub]

abbrev token := Term.var 0
def request (i : Nat) := Term.app (.var (i+1)) token
def supply (roles : Nat → Term) (x : Term) := Term.push x roles

theorem supplied (roles : ∀ i, Value (f i)) (v : Value x) : ∀ i, Value (supply f x i) :=
  push_values v roles

private theorem empty_add {a b : Demand} (h : a.add b = .absent) : a = .absent ∧ b = .absent := by
  cases a <;> cases b <;> simp_all [Demand.add]

private theorem empty_closure (h : Demand.mul .shared a = .absent) : a = .absent := by
  cases a <;> simp_all [Demand.mul]

/-- A subterm with zero demand on the selected variables is independent of
    their replacements. This also covers free occurrences beneath binders. -/
private theorem independent (e : Term) (h : demand e w = .absent)
    (agree : ∀ i, w i = .absent → s i = q i) : e.sub s = e.sub q := by
  have under {w : Nat → Demand} {s q : Nat → Term} (ok : ∀ i, w i = .absent → s i = q i) :
      ∀ i, extend .absent w i = .absent → Term.liftSub s i = Term.liftSub q i := by
    intro i z; cases i with
    | zero => rfl
    | succ i => exact congrArg (Term.rename Nat.succ) (ok i z)
  induction e generalizing w s q with
  | var => exact agree _ h
  | unit => rfl
  | app f x hf hx => simp only [Term.sub,hf (empty_add h).1 agree,hx (empty_add h).2 agree]
  | inst _ ih => exact congrArg Term.inst (ih h agree)
  | tabs _ ih => exact congrArg Term.tabs (ih (empty_closure h) agree)
  | lam _ ih => exact congrArg Term.lam (ih (empty_closure h) (under agree))
  | recFun _ ih => exact congrArg Term.recFun (ih (empty_closure h) (under (under agree)))

private theorem present (fs : Stack) (i : Nat) : demand (plug fs (request i)) (mark 0) ≠ .absent := by
  induction fs with
  | nil => simp [plug,request,token,demand,mark]
  | cons f _ ih =>
    cases f with
    | function => exact fun z => ih (empty_add z).1
    | argument => exact fun z => ih (empty_add z).2
    | typeArgument => exact ih

private theorem other_empty {a b : Demand} (h : a.add b ≠ .shared) (p : a ≠ .absent) : b = .absent := by
  cases a <;> cases b <;> simp_all [Demand.add]

/-- Updating the sole token changes only the hole. Every stored argument
    and reusable function sees the same environment after the callback. -/
theorem resume (fs : Stack) (i : Nat) (ok : demand (plug fs (request i)) (mark 0) ≠ .shared)
    (vf : ∀ j, Value (f j)) (vx : Value x) (y : Term) :
    plug (fs.map (Frame.sub (supply f x) (supplied vf vx))) y = (plug fs token).sub (supply f y) := by
  have fixed {e : Term} (zero : demand e (mark 0) = .absent) :
      e.sub (supply f x) = e.sub (supply f y) := by
    apply independent e zero
    intro j free; cases j with | zero => contradiction | succ j => rfl
  induction fs with
  | nil => rfl
  | cons frame fs ih =>
    cases frame with
    | function arg =>
      have no := fixed (other_empty ok (present fs i))
      simp [plug,Frame.plug,Frame.sub,Term.sub,ih (add_left_clear ok),no]
    | argument fn v =>
      have clear : (demand (plug fs (request i)) (mark 0)).add (demand fn (mark 0)) ≠ .shared := by
        rw [Demand.add_comm]; exact ok
      have no := fixed (other_empty clear (present fs i))
      simp [plug,Frame.plug,Frame.sub,Term.sub,ih (add_right_clear ok),no]
    | typeArgument => exact congrArg Term.inst (ih ok)

end Koto.RecursiveFunctions.Usage.Roles
