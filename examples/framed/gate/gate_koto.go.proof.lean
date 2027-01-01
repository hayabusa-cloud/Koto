import Proof.RoleContract
import Proof.RoleMinimum
open Koto.Role
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
namespace Recurring
def spec : Spec := ⟨[
  ⟨1, (.lit true), (.recv (.recv (.send (.ite (.ite (.slot 0) (.lit true) (.slot 1)) (.slot 2) (.lit false)) (.become 0 [(.ite (.ite (.slot 0) (.lit true) (.slot 1)) (.ite (.slot 2) (.lit false) (.lit true)) (.lit false))]))))⟩], [false, false, true], [], ⟨0, [false]⟩⟩
def entries : Entries := [⟨⟨0, [false]⟩, 0⟩, ⟨⟨0, [true]⟩, 4⟩]
def code : Koto.Branch.Code := [.receive 1 5, .receive 2 3, .action (.send (.bool true)) 0, .action (.send (.bool false)) 4, .receive 8 11, .receive 6 7, .action (.send (.bool false)) 0, .action (.send (.bool false)) 0, .receive 9 10, .action (.send (.bool true)) 0, .action (.send (.bool false)) 4, .receive 12 13, .action (.send (.bool true)) 0, .action (.send (.bool false)) 4]
def witness : ByteArray := (String.foldl (fun (b : ByteArray) c => b.push c.toUInt8) ByteArray.empty "role Gate {\x0a  type Visit = (foundKey: Bool, mayEnter: Bool);\x0a  type Turn = (open: Bool, keep: Bool);\x0a  fn decide(ready: Bool, allowed: Bool): Turn = Turn(ready && allowed, ready && !allowed);\x0a  fn enter(held: Bool, v: Visit): Turn = decide(held || v.foundKey, v.mayEnter);\x0a  reduce enter(false, Visit(true, false));\x0a  reduce fn holding(v: Visit): Turn = enter(true, v);\x0a  serve(false, enter) {\x0a    law access(held, v, t) = t.open == ((held || v.foundKey) && v.mayEnter);\x0a    law inventory(held, v, t) = t.keep == ((held || v.foundKey) && !t.open);\x0a  }\x0a}\x0a\x0ago {\x0a  import (\x0a    \x22code.hybscloud.com/kont\x22\x0a    \x22code.hybscloud.com/sess\x22\x0a    \x22code.hybscloud.com/takt\x22\x0a    \x22code.hybscloud.com/tempo\x22\x0a  )\x0a\x0a  func mayEnter(state tempo.Pair[bool, bool]) bool { return state.Left && state.Right }\x0a\x0a  // NewVisit fixes eligibility before the session carries either field.\x0a  func NewVisit(room Room, foundKey bool) Visit {\x0a    return Visit{foundKey, mayEnter(room.Observe())}\x0a  }\x0a\x0a  // ReceiveBool expands one session message in the field order of Visit.\x0a  func (h *Host) ReceiveBool() (bool, uint64, error) {\x0a    if h.second {\x0a      h.second = false\x0a      return h.allowed, 1, nil\x0a    }\x0a    if h.receive == nil {\x0a      _, h.receive = takt.Step(kont.ExprPerform(sess.Recv[Visit]{}))\x0a    }\x0a    v, next, err := sess.Advance(h.room, h.receive)\x0a    h.receive = next\x0a    if err != nil {\x0a      return false, 0, err\x0a    }\x0a    h.allowed, h.second = v.mayEnter, true\x0a    return v.foundKey, 1, nil\x0a  }\x0a}\x0a")
def slots := Koto.Installed.slotsOf spec.owned
theorem schema : Koto.Installed.fits slots spec.owned := Koto.Installed.numbered rfl
#print axioms schema
theorem checked : check spec code entries = true := by decide +kernel
theorem every_prefix (qs : List Poll) :
    ∃ ops next dst, run (source spec) (.again spec.start) qs = some (ops, next) ∧
      run (target code) 0 qs = some (ops, dst) ∧ fits code entries dst next = true :=
  preserves checked qs
theorem silent_steps : Recursive.budget spec = 2 := by decide +kernel
theorem silent_limit (loans : Koto.Lifetime.Loans) (k : Nat) :
    Koto.Observation.Distributed (Recursive.fixed spec (Recursive.keys entries) loans)
      (Recursive.entry spec (Recursive.keys entries)) Recursive.projection (Recursive.Storage code) k ↔
        2 ≤ k := by
  rw [← silent_steps]
  exact Recursive.budget_iff checked schema loans k
theorem decomposition (loans : Koto.Lifetime.Loans) :
    Koto.Observation.Distributed (Recursive.fixed spec (Recursive.keys entries) loans)
      (Recursive.entry spec (Recursive.keys entries)) Recursive.projection (Recursive.Storage code) 2 :=
  (silent_limit loans _).mpr (Nat.le_refl _)
#print axioms checked
#print axioms every_prefix
#print axioms silent_steps
#print axioms silent_limit
#print axioms decomposition
def before0 : List Expr := [(.ite (.ite (.lit false) (.lit true) (.lit true)) (.lit false) (.lit false)), (.ite (.ite (.lit false) (.lit true) (.lit true)) (.ite (.lit false) (.lit false) (.lit true)) (.lit false))]
def after0 : List Expr := [(.lit false), (.lit true)]
theorem reduction0 : ∀ bs : Bits, bs.length = 0 →
    before0.map (Expr.eval bs) = after0.map (Expr.eval bs) :=
  (Reduction.agree_iff _ _ _).mp (by decide +kernel)
#print axioms reduction0
theorem size0 : Reduction.NoLarger 0 before0 after0 :=
  (Reduction.check_iff _ _ _).mp (by decide +kernel)
#print axioms size0
def before1 : List Expr := [(.ite (.ite (.lit true) (.lit true) (.slot 0)) (.slot 1) (.lit false)), (.ite (.ite (.lit true) (.lit true) (.slot 0)) (.ite (.slot 1) (.lit false) (.lit true)) (.lit false))]
def after1 : List Expr := [(.slot 1), (.ite (.slot 1) (.lit false) (.lit true))]
theorem reduction1 : ∀ bs : Bits, bs.length = 2 →
    before1.map (Expr.eval bs) = after1.map (Expr.eval bs) :=
  (Reduction.agree_iff _ _ _).mp (by decide +kernel)
#print axioms reduction1
theorem size1 : Reduction.NoLarger 2 before1 after1 :=
  (Reduction.check_iff _ _ _).mp (by decide +kernel)
#print axioms size1
def contract : Contract := ⟨1, 2, 1, [(.ite (.ite (.slot 3) (.ite (.ite (.slot 0) (.lit true) (.slot 1)) (.slot 2) (.lit false)) (.ite (.ite (.ite (.slot 0) (.lit true) (.slot 1)) (.slot 2) (.lit false)) (.lit false) (.lit true))) (.lit true) (.lit false)), (.ite (.ite (.slot 4) (.ite (.ite (.slot 0) (.lit true) (.slot 1)) (.ite (.slot 3) (.lit false) (.lit true)) (.lit false)) (.ite (.ite (.ite (.slot 0) (.lit true) (.slot 1)) (.ite (.slot 3) (.lit false) (.lit true)) (.lit false)) (.lit false) (.lit true))) (.lit true) (.lit false))]⟩
def replies : List Expr := [(.ite (.ite (.slot 0) (.lit true) (.slot 1)) (.slot 2) (.lit false))]
def successor : List Expr := [(.ite (.ite (.slot 0) (.lit true) (.slot 1)) (.ite (.slot 2) (.lit false) (.lit true)) (.lit false))]
theorem laws : contract.accepts replies successor = true := by decide +kernel
theorem service : contract.Implements spec.start.args code :=
  Contract.implements (s := spec) laws rfl rfl checked
#print axioms laws
#print axioms service
end Recurring
open Recurring
