import Proof.Surface
import Proof.EndpointRender

/-! Sharing the continuation of a Boolean receive preserves the exact
    source program represented at each reachable address. -/

namespace Koto.SharedReceive

open Sequence (Value Action)
open Surface (Env Expr Program lookup)

def readsExpr : Expr → String → Bool
  | .literal _, _ => false
  | .var key, name => key == name
  | .choose e l r, name => readsExpr e name || readsExpr l name || readsExpr r name

def reads : Program → String → Bool
  | .pure e, name => readsExpr e name
  | .action _ p, name => reads p name
  | .send e p, name => readsExpr e name || reads p name
  | .receive _ key p, name => key != name && reads p name
  | .define key e p, name => readsExpr e name || (key != name && reads p name)
  | .branch e l r, name => readsExpr e name || reads l name || reads r name

def Agree (left right : Env) (used : String → Bool) : Prop :=
  ∀ name, used name = true → lookup name left = lookup name right

private theorem Agree.restrict {l r : Env} {f g : String → Bool}
    (h : Agree l r f) (sub : ∀ n, g n = true → f n = true) : Agree l r g :=
  fun n hn => h n (sub n hn)

private theorem Agree.bind {l r : Env} {used : String → Bool} (key : String) (v : Value)
    (h : Agree l r (fun n => key != n && used n)) :
    Agree ((key, v) :: l) ((key, v) :: r) used := by
  intro n hn
  by_cases same : n = key
  · simp [lookup, same]
  · simpa [lookup, same] using h n (by simp [Ne.symm same, hn])

private theorem Agree.expr {e : Expr} {l r : Env} (h : Agree l r (readsExpr e)) :
    e.eval l = e.eval r := by
  induction e with
  | literal => rfl
  | var name => exact h name (by simp [readsExpr])
  | choose e a b ie ia ib =>
    simp only [Expr.eval]
    rw [ie (h.restrict (by intro n hn; simp [readsExpr, hn])),
        ia (h.restrict (by intro n hn; simp [readsExpr, hn])),
        ib (h.restrict (by intro n hn; simp [readsExpr, hn]))]

/-- Agreement on free names preserves every operation and closed result. -/
theorem specialize_congr (p : Program) {l r : Env} (h : Agree l r (reads p)) :
    Surface.specialize p l = Surface.specialize p r := by
  induction p generalizing l r with
  | pure e => simp only [Surface.specialize, h.expr (e := e)]
  | action a p ih => simp only [Surface.specialize, ih h]
  | send e p ih =>
    simp only [Surface.specialize]
    rw [Agree.expr (e := e) (h.restrict (by intro n hn; simp [reads, hn])),
        ih (h.restrict (by intro n hn; simp [reads, hn]))]
  | receive ty key p ih =>
    have bindEq (v : Value) := ih (h := Agree.bind key v h)
    cases ty <;> simp only [Surface.specialize, bindEq]
  | define key e p ih =>
    have bindEq (v : Value) := ih (h := Agree.bind key v
      (h.restrict (by intro n hn; simp [reads, hn])))
    simp only [Surface.specialize, bindEq,
      Agree.expr (e := e) (h.restrict (by intro n hn; simp [reads, hn]))]
  | branch e a b ia ib =>
    simp only [Surface.specialize]
    rw [Agree.expr (e := e) (h.restrict (by intro n hn; simp [reads, hn])),
        ia (h.restrict (by intro n hn; simp [reads, hn])),
        ib (h.restrict (by intro n hn; simp [reads, hn]))]

private theorem unused (p : Program) (name : String) (env : Env) (v w : Value)
    (dead : reads p name = false) :
    Surface.specialize p ((name, v) :: env) = Surface.specialize p ((name, w) :: env) := by
  apply specialize_congr
  intro n hn
  have different : n ≠ name := by rintro rfl; simp [dead] at hn
  simp [lookup, different]

inductive Residual where
  | pure (v : Value)
  | seq (a : Action) (rest : Residual)
  | receive (yes no : Residual)
  | shared (rest : Residual)
  deriving DecidableEq

def expand : Residual → Branch.Program
  | .pure v => .pure v
  | .seq a p => .seq a (expand p)
  | .receive y n => .receive (expand y) (expand n)
  | .shared p => let tail := expand p; .receive tail tail

def specialize : Program → Env → Option Residual
  | .pure e, env => (e.eval env).map .pure
  | .action a p, env => (specialize p env).map (.seq a)
  | .send e p, env => (e.eval env).bind fun v => (specialize p env).map (.seq (.send v))
  | .define key e p, env => (e.eval env).bind fun v => specialize p ((key, v) :: env)
  | .receive .unit key p, env => (specialize p ((key, .unit) :: env)).map (.seq (.recv .unit))
  | .receive .bool key p, env => do
    let yes ← specialize p ((key, .bool true) :: env)
    if reads p key then
      return .receive yes (← specialize p ((key, .bool false) :: env))
    else return .shared yes
  | .branch e y n, env => (e.eval env).bind fun
      | .bool true => specialize y env
      | .bool false => specialize n env
      | .unit => none

/-- Compact specialization succeeds exactly when the ordinary one does. -/
theorem specialize_exact (p : Program) (env : Env) :
    (specialize p env).map expand = Surface.specialize p env := by
  induction p generalizing env with
  | pure e => rw [specialize, Surface.specialize]; cases e.eval env <;> rfl
  | action a p ih =>
    rw [specialize, Surface.specialize, ← ih]
    cases specialize p env <;> rfl
  | send e p ih =>
    rw [specialize, Surface.specialize, ← ih]
    cases e.eval env <;> cases specialize p env <;> rfl
  | define key e p ih =>
    cases he : e.eval env <;> simp [specialize, Surface.specialize, he, ih]
  | branch e y n iy ino =>
    cases he : e.eval env with
    | none => simp [specialize, Surface.specialize, he]
    | some v => cases v with
      | unit => simp [specialize, Surface.specialize, he]
      | bool bit => cases bit <;> simp [specialize, Surface.specialize, he, iy, ino]
  | receive ty key p ih =>
    cases ty with
    | unit =>
      rw [specialize, Surface.specialize, ← ih]
      cases specialize p ((key, .unit) :: env) <;> rfl
    | bool =>
      cases hr : reads p key with
      | true =>
        simp only [Surface.specialize, ← ih]
        cases hy : specialize p ((key, .bool true) :: env) <;>
          cases hn : specialize p ((key, .bool false) :: env) <;>
          simp [specialize, hr, hy, hn, expand]
      | false =>
        rw [Surface.specialize, ← unused p key env (.bool true) (.bool false) hr, ← ih]
        cases hy : specialize p ((key, .bool true) :: env) <;>
          simp [specialize, hr, hy, expand]

theorem source {p : Program} {env : Env} {r : Residual} (h : specialize p env = some r) :
    Surface.specialize p env = some (expand r) := by rw [← specialize_exact, h]; rfl

/-- A shared residual can also verify an older layout with two distinct
    destinations. Only identical source and target successors can skip a visit. -/
def matchesAt (g : Branch.Code) (pc : Nat) : Residual → Bool
  | .pure v => g[pc]? == some (.ret v)
  | .seq a p => match g[pc]? with
    | some (.action b dst) => b == a && matchesAt g dst p
    | _ => false
  | .receive y n => match g[pc]? with
    | some (.receive l r) => matchesAt g l y && matchesAt g r n
    | _ => false
  | .shared p => match g[pc]? with
    | some (.receive l r) => matchesAt g l p && (if l = r then true else matchesAt g r p)
    | _ => false

theorem matches_exact (g : Branch.Code) (pc : Nat) (p : Residual) :
    matchesAt g pc p = Branch.matchCode g pc (expand p) := by
  induction p generalizing pc with
  | pure => rfl
  | seq a p ih =>
    cases row : g[pc]? with
    | none => simp [matchesAt, expand, Branch.matchCode, row]
    | some i => cases i <;> simp [matchesAt, expand, Branch.matchCode, row, ih]
  | receive y n iy ino =>
    cases row : g[pc]? with
    | none => simp [matchesAt, expand, Branch.matchCode, row]
    | some i => cases i <;> simp [matchesAt, expand, Branch.matchCode, row, iy, ino]
  | shared p ih =>
    cases row : g[pc]? with
    | none => simp [matchesAt, expand, Branch.matchCode, row]
    | some i =>
      cases i <;> simp [matchesAt, expand, Branch.matchCode, row, ih]
      rename_i l r
      by_cases eq : l = r <;> simp_all

def addresses (g : Branch.Code) (pc : Nat) : Residual → List Nat
  | .pure _ => [pc]
  | .seq _ p => pc :: (match g[pc]? with
    | some (.action _ dst) => addresses g dst p
    | _ => [])
  | .receive y n => pc :: (match g[pc]? with
    | some (.receive l r) => addresses g l y ++ addresses g r n
    | _ => [])
  | .shared p => pc :: (match g[pc]? with
    | some (.receive l r) => addresses g l p ++ (if l = r then [] else addresses g r p)
    | _ => [])

theorem mem_addresses (g : Branch.Code) (pc atPC : Nat) (p : Residual) :
    atPC ∈ addresses g pc p ↔ atPC ∈ EndpointImage.addresses g pc (expand p) := by
  induction p generalizing pc with
  | pure => rfl
  | seq a p ih =>
    cases row : g[pc]? with
    | none => simp [addresses, expand, EndpointImage.addresses, row]
    | some i => cases i <;> simp [addresses, expand, EndpointImage.addresses, row, ih]
  | receive y n iy ino =>
    cases row : g[pc]? with
    | none => simp [addresses, expand, EndpointImage.addresses, row]
    | some i => cases i <;> simp [addresses, expand, EndpointImage.addresses, row, iy, ino]
  | shared p ih =>
    cases row : g[pc]? with
    | none => simp [addresses, expand, EndpointImage.addresses, row]
    | some i =>
      cases i <;> simp [addresses, expand, EndpointImage.addresses, row, ih]
      rename_i l r
      by_cases eq : l = r <;> simp_all

def covers (g : Branch.Code) (p : Residual) : Bool :=
  let visited := addresses g 0 p
  (List.range g.length).all visited.contains

theorem coverage {g : Branch.Code} {p : Residual} :
    covers g p = true ↔ ∀ pc < g.length, pc ∈ EndpointImage.addresses g 0 (expand p) := by
  simp [covers, mem_addresses]

namespace Discard

def program : List String → Program
  | [] => .action .close (.pure (.literal .unit))
  | name :: rest => .receive .bool name (program rest)

def residual : Nat → Residual
  | 0 => .seq .close (.pure .unit)
  | n+1 => .shared (residual n)

private theorem closed (names : List String) (key : String) : reads (program names) key = false := by
  induction names <;> simp_all [program, reads, readsExpr]

theorem specialized (names : List String) (env : Env) :
    specialize (program names) env = some (residual names.length) := by
  induction names generalizing env with
  | nil => rfl
  | cons name rest ih => simp [program, residual, specialize, ih, closed]

end Discard

/-- At a fixed layout, discard the received bit precisely when both graph
    edges already have the same destination. -/
def discardEqual : Branch.Instruction → Branch.Instruction
  | .receive y n => if y = n then .action (.recv .bool) y else .receive y n
  | i => i

private theorem row_discard (pc : Nat) (i : Branch.Instruction) :
    EndpointTarget.row pc (discardEqual i) = EndpointTarget.row pc i := by
  cases i with
  | action | ret => rfl
  | receive y n => by_cases eq : y = n <;> simp [discardEqual, EndpointTarget.row, eq]

theorem table_discard (g : Branch.Code) :
    EndpointTarget.table (g.map discardEqual) = EndpointTarget.table g := by
  apply List.ext_getElem?
  intro pc
  simp only [EndpointTarget.fetch, List.getElem?_map]
  cases g[pc]? with
  | none => rfl
  | some i => exact congrArg some (row_discard pc i)

/-- Equality of the complete rendered result, including the Wasm bytes. -/
theorem render_discard (ext : String) (g : Branch.Code) :
    EndpointRender.render ext (g.map discardEqual) = EndpointRender.render ext g := by
  unfold EndpointRender.render
  rw [table_discard]

end Koto.SharedReceive
