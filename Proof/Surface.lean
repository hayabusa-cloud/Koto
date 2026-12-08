import Proof.Branch

/-! Named finite source programs and checked specialization. Source transitions
    evaluate expressions in an environment independently of the decision tree. -/

namespace Koto.Surface

open Sequence (Action Value Ty State Control)
open Branch (Reply)

abbrev Env := List (String × Value)

def lookup (name : String) : Env → Option Value
  | [] => none
  | (key, value) :: rest => if name = key then some value else lookup name rest

inductive Expr where
  | literal (value : Value)
  | var (name : String)
  | choose (test yes no : Expr)
  deriving DecidableEq, Repr

def Expr.eval : Expr → Env → Option Value
  | .literal v, _ => some v
  | .var name, env => lookup name env
  | .choose test yes no, env => (test.eval env).bind fun
      | .bool true => yes.eval env
      | .bool false => no.eval env
      | .unit => none

inductive Program where
  | pure (value : Expr)
  | action (action : Action) (rest : Program)
  | send (value : Expr) (rest : Program)
  | receive (payload : Ty) (name : String) (rest : Program)
  | define (name : String) (value : Expr) (rest : Program)
  | branch (condition : Expr) (yes no : Program)
  deriving DecidableEq, Repr

def specialize : Program → Env → Option Branch.Program
  | .pure e, env => (e.eval env).map Branch.Program.pure
  | .action a p, env => (specialize p env).map (Branch.Program.seq a)
  | .send e p, env => (e.eval env).bind fun v =>
      (specialize p env).map (Branch.Program.seq (.send v))
  | .define name e p, env => (e.eval env).bind fun v => specialize p ((name, v) :: env)
  | .receive .unit name p, env =>
      (specialize p ((name, .unit) :: env)).map (Branch.Program.seq (.recv .unit))
  | .receive .bool name p, env =>
      (specialize p ((name, .bool true) :: env)).bind fun yes =>
        (specialize p ((name, .bool false) :: env)).map (Branch.Program.receive yes)
  | .branch e yes no, env => (e.eval env).bind fun
      | .unit => none
      | .bool true => specialize yes env
      | .bool false => specialize no env

/-- A local definition contributes no node to the specialized program. -/
theorem specialize_define {e : Expr} {v : Value} {env : Env} (eval : e.eval env = some v)
    (name : String) (p : Program) :
    specialize (.define name e p) env = specialize p ((name, v) :: env) := by
  simp [specialize, eval]

inductive Specializes : Program → Env → Branch.Program → Prop where
  | pure : e.eval env = some v → Specializes (.pure e) env (.pure v)
  | action : Specializes p env b → Specializes (.action a p) env (.seq a b)
  | send : e.eval env = some v → Specializes p env b →
      Specializes (.send e p) env (.seq (.send v) b)
  | define : e.eval env = some v → Specializes p ((name, v) :: env) b →
      Specializes (.define name e p) env b
  | unit : Specializes p ((name, .unit) :: env) b →
      Specializes (.receive .unit name p) env (.seq (.recv .unit) b)
  | bool : Specializes p ((name, .bool true) :: env) yes →
      Specializes p ((name, .bool false) :: env) no →
      Specializes (.receive .bool name p) env (.receive yes no)
  | branch : e.eval env = some (.bool value) →
      Specializes (if value then yes else no) env b →
      Specializes (.branch e yes no) env b

theorem specialize_sound {p : Program} {env : Env} {b : Branch.Program}
    (h : specialize p env = some b) : Specializes p env b := by
  induction p generalizing env b with
  | pure e =>
    obtain ⟨v, eval, rfl⟩ := Option.map_eq_some_iff.mp h
    exact .pure eval
  | action a p ih =>
    obtain ⟨tail, rest, rfl⟩ := Option.map_eq_some_iff.mp h
    exact .action (ih rest)
  | send e p ih =>
    obtain ⟨v, eval, tail, rest, rfl⟩ :=
      (by simpa only [specialize, Option.bind_eq_some_iff, Option.map_eq_some_iff] using h)
    exact .send eval (ih rest)
  | define name e p ih =>
    obtain ⟨v, eval, rest⟩ := Option.bind_eq_some_iff.mp h
    exact .define eval (ih rest)
  | receive ty name p ih =>
    cases ty with
    | unit =>
      obtain ⟨tail, rest, rfl⟩ := Option.map_eq_some_iff.mp h
      exact .unit (ih rest)
    | bool =>
      obtain ⟨yes, left, no, right, rfl⟩ :=
        (by simpa only [specialize, Option.bind_eq_some_iff, Option.map_eq_some_iff] using h)
      exact .bool (ih left) (ih right)
  | branch e yes no iy ino =>
    obtain ⟨v, eval, selected⟩ := Option.bind_eq_some_iff.mp h
    cases v with
    | unit => contradiction
    | bool value =>
      cases value with
      | false => exact .branch eval (ino selected)
      | true => exact .branch eval (iy selected)

theorem specialize_complete {p : Program} {env : Env} {b : Branch.Program}
    (h : Specializes p env b) : specialize p env = some b := by
  induction h with
  | pure eval => simp [specialize, eval]
  | action _ ih => simp [specialize, ih]
  | send eval _ ih => simp [specialize, eval, ih]
  | define eval _ ih => simp [specialize, eval, ih]
  | unit _ ih => simp [specialize, ih]
  | bool _ _ iy ino => simp [specialize, iy, ino]
  | @branch value env e yes no b eval _ ih =>
    cases value <;> simp_all [specialize]

theorem specialize_iff {p : Program} {env : Env} {b : Branch.Program} :
    specialize p env = some b ↔ Specializes p env b :=
  ⟨specialize_sound, specialize_complete⟩

structure Config where
  program : Program
  env : Env
  state : State

inductive Active : Program → Prop where
  | action : Active (.action a p)
  | send : Active (.send e p)
  | receive : Active (.receive ty name p)

/-- A source attempt follows pure conditionals before its single host action.
    A receive binds a value only on commitment. Pending payloads are ignored. -/
inductive Step : Config → Reply → Config → Prop where
  | action (valid : a.Valid s after) :
      Step ⟨.action a p, env, s⟩ ⟨⟨progress, .ok⟩, value⟩ ⟨p, env, after⟩
  | send (eval : e.eval env = some v) (valid : (Action.send v).Valid s after) :
      Step ⟨.send e p, env, s⟩ ⟨⟨progress, .ok⟩, value⟩ ⟨p, env, after⟩
  | unit (valid : (Action.recv .unit).Valid s after) :
      Step ⟨.receive .unit name p, env, s⟩ ⟨⟨progress, .ok⟩, value⟩
        ⟨p, (name, .unit) :: env, after⟩
  | bool (valid : (Action.recv .bool).Valid s after) :
      Step ⟨.receive .bool name p, env, s⟩ ⟨⟨progress, .ok⟩, value⟩
        ⟨p, (name, .bool value) :: env, after⟩
  | wait (active : Active p) (pending : ctrl ≠ .ok) :
      Step ⟨p, env, s⟩ ⟨⟨progress, ctrl⟩, value⟩ ⟨p, env, s⟩
  | defineOk (eval : e.eval env = some v) (ok : reply.observation.control = .ok)
      (step : Step ⟨p, (name, v) :: env, s⟩ reply next) :
      Step ⟨.define name e p, env, s⟩ reply next
  | defineWait (eval : e.eval env = some v) (pending : reply.observation.control ≠ .ok)
      (step : Step ⟨p, (name, v) :: env, s⟩ reply next) :
      Step ⟨.define name e p, env, s⟩ reply ⟨.define name e p, env, s⟩
  | branch (eval : e.eval env = some (.bool value))
      (step : Step ⟨if value then yes else no, env, s⟩ reply next) :
      Step ⟨.branch e yes no, env, s⟩ reply next

inductive Returns : Program → Env → Value → Prop where
  | pure : e.eval env = some v → Returns (.pure e) env v
  | define : e.eval env = some v → Returns p ((name, v) :: env) result →
      Returns (.define name e p) env result
  | branch : e.eval env = some (.bool value) →
      Returns (if value then yes else no) env v → Returns (.branch e yes no) env v

theorem Step.noncommitting {c next : Config} {reply : Reply}
    (step : Step c reply next) (pending : reply.observation.control ≠ .ok) :
    next.env = c.env ∧ next.state = c.state := by
  induction step with
  | action => exact False.elim (pending rfl)
  | send => exact False.elim (pending rfl)
  | unit => exact False.elim (pending rfl)
  | bool => exact False.elim (pending rfl)
  | wait => exact ⟨rfl, rfl⟩
  | defineOk _ ok => exact False.elim (pending ok)
  | defineWait => exact ⟨rfl, rfl⟩
  | branch _ _ ih => exact ih pending

theorem Specializes.source_step {p : Program} {env : Env} {b : Branch.Program}
    (h : Specializes p env b) {s after : State} {reply : Reply} {rest : Branch.Program}
    (step : Branch.Step ⟨b, s⟩ reply ⟨rest, after⟩) :
    ∃ p' env', Step ⟨p, env, s⟩ reply ⟨p', env', after⟩ ∧ Specializes p' env' rest := by
  induction h generalizing s after rest with
  | pure eval =>
    cases step with
    | wait active => exact False.elim (active _ rfl)
  | action tail ih =>
    cases step with
    | commit valid => exact ⟨_, _, .action valid, tail⟩
    | wait active pending => exact ⟨_, _, .wait .action pending, .action tail⟩
  | send eval tail ih =>
    cases step with
    | commit valid => exact ⟨_, _, .send eval valid, tail⟩
    | wait active pending => exact ⟨_, _, .wait .send pending, .send eval tail⟩
  | define eval related ih =>
    obtain ⟨p', env', first, tail⟩ := ih step
    by_cases ok : reply.observation.control = .ok
    · exact ⟨p', env', .defineOk eval ok first, tail⟩
    · cases step.noncommitting ok
      exact ⟨_, _, .defineWait eval ok first, .define eval related⟩
  | unit tail ih =>
    cases step with
    | commit valid => exact ⟨_, _, .unit valid, tail⟩
    | wait active pending => exact ⟨_, _, .wait .receive pending, .unit tail⟩
  | bool left right iy ino =>
    cases step with
    | @receive _ _ _ _ _ value valid =>
      exact ⟨_, _, .bool valid, by cases value <;> assumption⟩
    | wait active pending => exact ⟨_, _, .wait .receive pending, .bool left right⟩
  | branch eval selected ih =>
    obtain ⟨p', env', source, related⟩ := ih step
    exact ⟨p', env', .branch eval source, related⟩

theorem Specializes.source_return {p : Program} {env : Env} {v : Value}
    (h : Specializes p env (.pure v)) : Returns p env v := by
  generalize eq : Branch.Program.pure v = b at h
  induction h with
  | pure eval => cases eq; exact .pure eval
  | define eval _ ih => exact .define eval (ih eq)
  | action => cases eq
  | send => cases eq
  | unit => cases eq
  | bool => cases eq
  | branch eval selected ih => exact .branch eval (ih eq)

inductive Run : Config → List Reply → Config → Prop where
  | nil : Run c [] c
  | cons : Step c reply next → Run next replies last → Run c (reply :: replies) last

theorem Specializes.source_run {b rest : Branch.Program} {s after : State}
    {replies : List Reply} (run : Branch.Run ⟨b, s⟩ replies ⟨rest, after⟩)
    {p : Program} {env : Env} (h : Specializes p env b) :
    ∃ p' env', Run ⟨p, env, s⟩ replies ⟨p', env', after⟩ ∧ Specializes p' env' rest := by
  generalize start : (⟨b, s⟩ : Branch.Config) = c at run
  generalize finish : (⟨rest, after⟩ : Branch.Config) = last at run
  induction run generalizing b s rest after p env with
  | nil =>
    cases start
    cases finish
    exact ⟨p, env, .nil, h⟩
  | @cons c reply next replies last step run ih =>
    cases start
    obtain ⟨middle, middleEnv, first, related⟩ := h.source_step step
    obtain ⟨p', env', tail, related'⟩ := ih related rfl finish
    exact ⟨p', env', .cons first tail, related'⟩

theorem machine_source_run {p : Program} {env : Env} {b : Branch.Program}
    {code : Branch.Code} {pc : Nat} {s : State} {replies : List Reply} {last : Branch.Machine}
    (specialized : specialize p env = some b) (rep : Branch.Represents code pc b)
    (run : Branch.MachineRun code ⟨pc, s⟩ replies last) :
    ∃ p' env' rest, Run ⟨p, env, s⟩ replies ⟨p', env', last.state⟩ ∧
      Specializes p' env' rest ∧ Branch.Represents code last.position rest := by
  obtain ⟨rest, source, represented⟩ := run.source_run rep
  obtain ⟨p', env', source', related⟩ := Specializes.source_run source (specialize_sound specialized)
  exact ⟨p', env', rest, source', related, represented⟩

theorem machine_source_return {p : Program} {env : Env} {b : Branch.Program}
    {code : Branch.Code} {pc : Nat} {s : State} {replies : List Reply} {last : Branch.Machine}
    {v : Value} (specialized : specialize p env = some b)
    (rep : Branch.Represents code pc b) (run : Branch.MachineRun code ⟨pc, s⟩ replies last)
    (returned : code[last.position]? = some (.ret v)) :
    ∃ p' env', Run ⟨p, env, s⟩ replies ⟨p', env', last.state⟩ ∧ Returns p' env' v := by
  have source := run.return_run rep returned
  obtain ⟨p', env', execution, related⟩ := Specializes.source_run source (specialize_sound specialized)
  exact ⟨p', env', execution, related.source_return⟩

namespace Examples

def echo : Program := .receive .bool "reply"
  (.branch (.var "reply")
    (.send (.var "reply") (.pure (.var "reply")))
    (.send (.var "reply") (.pure (.var "reply"))))

def echoTree : Branch.Program := .receive
  (.seq (.send (.bool true)) (.pure (.bool true)))
  (.seq (.send (.bool false)) (.pure (.bool false)))

theorem echo_specialized : specialize echo [] = some echoTree := by decide

theorem wrong_value_rejected :
    specialize echo [] ≠ some (.receive
      (.seq (.send (.bool false)) (.pure (.bool false)))
      (.seq (.send (.bool true)) (.pure (.bool true)))) := by decide

theorem unbound_rejected : specialize (.pure (.var "missing")) [] = none := by decide

theorem nonbool_condition_rejected :
    specialize (.branch (.literal .unit) (.pure (.literal .unit)) (.pure (.literal .unit))) [] = none := by decide

theorem unit_binding :
    specialize (.receive .unit "value" (.pure (.var "value"))) [] =
      some (.seq (.recv .unit) (.pure .unit)) := by decide

theorem older_binding_kept :
    specialize (.receive .bool "second" (.pure (.var "first"))) [("first", .bool true)] =
      some (.receive (.pure (.bool true)) (.pure (.bool true))) := by decide

theorem pending_receive_ignores_value (progress : Nat) (value : Bool) (s : State) :
    Step ⟨echo, [], s⟩ ⟨⟨progress, .wouldBlock⟩, value⟩ ⟨echo, [], s⟩ :=
  .wait .receive (by decide)

end Examples

end Koto.Surface
