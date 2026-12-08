import Proof.OpenHandler

/-! A saved stack transforms an open computation. A delimiter can act on
any matching operation in its input. The output type of each frame is the
input type of the next one. -/
namespace Koto.SavedStack
open EffectHandler (Tree Mode)

inductive Stack (F : Type → Type → Type 1) : Type → Type → Type 1 where
  | done : Stack F X X
  | push (frame : F X Y) (outer : Stack F Y Z) : Stack F X Z

def Stack.append : Stack F X Y → Stack F Y Z → Stack F X Z
  | .done, outer => outer
  | .push f inner, outer => .push f (inner.append outer)

def Stack.interpret (s : Stack F X Y) {V : Type → Type u}
    (apply : {A B : Type} → F A B → V A → V B) (p : V X) : V Y :=
  match s with
  | .done => p
  | .push f tail => tail.interpret (V := V) apply (apply f p)

theorem interpret_append {V : Type → Type u} (apply : {A B : Type} → F A B → V A → V B)
    (inner : Stack F X Y) (outer : Stack F Y Z) (p : V X) :
    (inner.append outer).interpret (V := V) apply p =
      outer.interpret (V := V) apply (inner.interpret (V := V) apply p) := by
  induction inner with
  | done => rfl
  | push f tail ih => exact ih outer (apply f p)

def Stack.map (lower : {A B : Type} → F A B → G A B) : Stack F X Y → Stack G X Y
  | .done => .done
  | .push f tail => .push (lower f) (tail.map lower)

variable {Op : Type} {Answer : Op → Type}
local notation "T" => Tree Op Answer
local notation "O" => OpenHandler.Frames Op Answer

inductive Frame (Op : Type) (Answer : Op → Type) : Type → Type → Type 1 where
  | bind (next : X → Tree Op Answer Y) : Frame Op Answer X Y
  | delimiter (mode : Mode X Y Z) (handler : EffectHandler.Handler Op Answer X Y Z) :
      Frame Op Answer X Y

def Frame.plug : Frame Op Answer X Y → T X → T Y
  | .bind k, p => p.bind k
  | .delimiter m h, p => (EffectHandler.handle m h p).code

def Frame.run : Frame Op Answer X Y → T X → T Y
  | .bind k, p => p.bind k
  | .delimiter m h, p => (EffectHandler.dispatch m h (EffectHandler.handle m h) p).code

theorem run_plug (s : Stack (Frame Op Answer) X Y) (p : T X) :
    s.interpret (V := T) Frame.run p = s.interpret (V := T) Frame.plug p := by
  induction s with
  | done => rfl
  | push f rest ih =>
    have step : f.run p = f.plug p := by
      cases f <;> simp [Frame.run, Frame.plug, EffectHandler.dispatch_handle]
    exact (ih (f.run p)).trans (congrArg (rest.interpret (V := T) Frame.plug) step)

/-- Source bindings and handler clauses retain their open disposition
checks until the whole stack has been applied. -/
inductive OpenFrame (Op : Type) (Answer : Op → Type) : Type → Type → Type 1 where
  | bind (next : OpenHandler.Frames Op Answer X Y) : OpenFrame Op Answer X Y
  | delimiter (mode : Mode X Y Z) (handler : OpenHandler.Handler Op Answer X Y Z) :
      OpenFrame Op Answer X Y

def OpenFrame.plug : OpenFrame Op Answer X Y → O E X → O E Y
  | .bind k, p => OpenHandler.seq p k
  | .delimiter m h, p => OpenHandler.handle m h p

def OpenFrame.lower : OpenFrame Op Answer X Y → Frame Op Answer X Y
  | .bind k => .bind (OpenHandler.erase k)
  | .delimiter m h => .delimiter m h.tree

def plug (s : Stack (OpenFrame Op Answer) X Y) (p : O E X) : O E Y :=
  s.interpret (V := OpenHandler.Frames Op Answer E) OpenFrame.plug p

theorem erase_plug (s : Stack (OpenFrame Op Answer) X Y) (p : O E X) (env : E) :
    OpenHandler.erase (plug s p) env =
      (s.map OpenFrame.lower).interpret (V := T) Frame.run (OpenHandler.erase p env) := by
  rw [run_plug]
  induction s with
  | done => rfl
  | push f tail ih =>
    have step : OpenHandler.erase (f.plug p) env = f.lower.plug (OpenHandler.erase p env) := by
      cases f with
      | bind k => exact OpenHandler.erase_seq p k env
      | delimiter m h => exact OpenHandler.erase_handle m h p env
    simpa only [plug, Stack.interpret, Stack.map, step] using ih (f.plug p)

theorem extract_iff (s : Stack (OpenFrame Op Answer) X Sequence.Value) (p : O E X) (env : E)
    (image : Branch.Program) :
    OpenHandler.extract (plug s p) env = some image ↔
      OpenHandler.obligations (plug s p) env ∧
      EffectHandler.endpoint ((s.map OpenFrame.lower).interpret (V := T) Frame.run (OpenHandler.erase p env)) =
        some image := by
  rw [OpenHandler.extract_iff, erase_plug]

end Koto.SavedStack
