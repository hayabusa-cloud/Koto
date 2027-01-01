import Proof.RoleExecution
import Proof.KernelExecute

/-! One closed program for all turns of a role. Function names are the
    checked declaration keys, including their data arguments. The program
    uses no installed address, trace, future input or turn bound. -/
namespace Koto.Role.Recursive
open Koto.Role.Execution (session cleanup)
open Sequence (Resource Value State Action)
open Kernel (Term Interface Program Typed Entry Guarded Offer)

def keys (es : Entries) := es.map Prod.fst

def term (ks : List Key) : Plan → Term Value
  | .again k => .call (fun _ => ks.idxOf k) (.lit .unit)
  | .send a p => .bind (.action a) (term ks p)
  | .receive y n => .bind (.action (.recv .bool))
      (.branch (· == .bool true) (.var 0) (term ks y) (term ks n))
  | .done => .ret (.lit .unit)

def program (s : Spec) (ks : List Key) : Program Value where
  code i := term ks ((ks[i]?.bind (enter s)).getD .done)
  handler _ := ⟨.ret (.var 0),fun _ => none⟩
  pureValue _ := .unit
  reply a b := if a = .recv .bool then .bool b else .unit

def result : Kernel.Port Value := ⟨fun _ _ => False,(· = .unit),⟨[],none⟩⟩

def signature (s : Spec) (ks : List Key) : Interface Value where
  input _ _ := False
  answer _ _ := False
  fn i := ⟨fun v => v = .unit ∧ i < ks.length,⟨s.owned,some .end⟩,
    result.effects,result.result,result.finish⟩
  region _ := ⟨result,result⟩
  eval _ v := v = .unit
  reply a v := v.type = if a = .recv .bool then .bool else .unit

variable {s : Spec} {es : Entries} {g : Branch.Code} {i : Nat} {k : Key}
  {ks : List Key} {p : Plan}

theorem closed (ks : List Key) (p : Plan) (σ : Nat → Kernel.Atom Value) :
    (term ks p).sub σ = term ks p := by
  induction p generalizing σ with
  | again | done => rfl
  | send _ _ ih => simp only [term,Kernel.Term.sub,ih]
  | receive _ _ yes no =>
    simp only [term,Kernel.Term.sub,Kernel.Atom.sub,Kernel.under,yes,no]

theorem address (fit : fits g es i (.again k) = true) : k ∈ keys es :=
  List.mem_map.mpr ⟨(k,i),by simpa [fits] using fit,rfl⟩

theorem invoke (mem : k ∈ ks) :
    Kernel.Step (program s ks) (term ks (.again k))
      (term ks ((enter s k).getD .done)) := by
  have h := List.idxOf_lt_length_of_mem mem
  have get := (List.getElem?_eq_getElem h).trans (congrArg some (List.getElem_idxOf h))
  have one : Kernel.Step (program s ks) (term ks (.again k))
      (((program s ks).code (ks.idxOf k)).sub (Kernel.single .unit)) := .call rfl
  simpa only [program,get,Option.bind_some,closed] using one

abbrev Body (s : Spec) (ks : List Key) (Γ : Kernel.Context Value) (st : State) (p : Plan) :=
  Typed (signature s ks) Γ result.effects st (term ks p) result.result result.finish

theorem call (mem : k ∈ ks) : Body s ks Γ ⟨s.owned,some .end⟩ (.again k) :=
  .call (A := result.result) (.lit rfl) fun _ arg =>
    ⟨⟨arg,List.idxOf_lt_length_of_mem mem⟩,rfl,.refl _,rfl,rfl⟩

private theorem retire (rs : List Resource) (Γ) : Body s ks Γ ⟨rs,none⟩ (cleanup rs) := by
  induction rs generalizing Γ with
  | nil => exact .ret (.lit rfl)
  | cons r rs ih =>
    refine .bind (.action (.release (by simp))) ?_
    simp only [List.erase_cons_head]
    exact ih _

theorem body (f : Follows s.owned w p) (fit : fits g es i p = true) (Γ) :
    Body s (keys es) Γ ⟨s.owned,some (session w)⟩ p := by
  induction f generalizing i Γ with
  | recur => exact call (address fit)
  | finish => exact .bind (.action .close) (retire _ _)
  | send _ ih =>
    simp only [fits] at fit
    split at fit <;> try contradiction
    exact .bind (.action .send) (ih (Bool.and_eq_true _ _ |>.mp fit).2 _)
  | recv _ _ yes no =>
    simp only [fits] at fit
    split at fit <;> try contradiction
    obtain ⟨y,n⟩ := Bool.and_eq_true _ _ |>.mp fit
    exact .bind (.action .recv) (.branch (.var rfl) (yes y _) (no n _))

private theorem first (f : Follows rs w p) (h : w ≠ []) :
    Entry (some (session w)) ⟨rs,some .end⟩ ⟨rs,some (session w)⟩ (term ks p) := by
  cases f with
  | recur | finish => exact (h rfl).elim
  | @send _ _ bit _ => exact .turn (.send (v := .bool bit)) (.bind .action)
  | recv => exact .turn .recv (.bind .action)

/-- Both arms type check before observing the reply. Only a function
    with a checked key can be entered, and each exposes a transfer. -/
theorem checked (ok : check s g es = true) :
    Guarded (some (session s.word)) (signature s (keys es)) (program s (keys es)) := by
  refine ⟨?_,fun _ => ⟨.ret (.var rfl),fun _ _ h => h.elim,fun _ _ _ _ h => h.elim⟩,
    fun _ _ _ _ => rfl,?_⟩
  · intro i v arg
    have lt : i < (keys es).length := arg.2
    have present : ∃ e, es[i]? = some e :=
      ⟨_,List.getElem?_eq_getElem (by simpa [keys] using lt)⟩
    obtain ⟨⟨key,pc⟩,get⟩ := present
    have fit : fits g es pc (.again key) = true :=
      List.contains_iff_mem.mpr (List.mem_of_getElem? get)
    obtain ⟨p,found,follows,atPC⟩ := turn_contract ok fit
    have ne : s.word ≠ [] := by
      intro eq
      simp [check,eq] at ok
    simp only [program,keys,List.getElem?_map,get,Option.map_some,Option.bind_some,
      found,Option.getD_some,closed]
    exact ⟨_,first follows ne,body follows atPC []⟩
  · intro a b
    change (if a = Action.recv .bool then Value.bool b else .unit).type = _
    by_cases h : a = Action.recv .bool <;> simp [h,Value.type]

end Koto.Role.Recursive
