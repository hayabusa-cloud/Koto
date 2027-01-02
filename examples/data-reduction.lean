import SourceNormalization
import SourceInference

/-! Closing inputs and preserving the chosen handle through source contractions. -/
namespace Koto.SourceData
variable {Γ Δ Ω : Scope} {e : Term} {a t : Ty} {i : Nat}


open LexicalOwnership (Schema)
open Sequence (Kind)

/-- Leave the named handles opaque and substitute actual ordinary
    inputs. Variables under binders are shifted, never captured. -/
def fill (j : Nat) (flags : List Bool) : Action
  | 0, i =>
    if i < j then .var i else ((flags[i-j]?).map Term.bool).getD (.var i)
  | _+1, 0 => .var 0
  | d+1, i+1 => (fill j flags d i).weaken

def close (s : Schema) (flags : List Bool) (e : Term) := e.act (fill s.length flags) 0

def Covered (j : Nat) (xs : List Bool) (Γ : Scope) :=
  ∀ {i a Δ}, Reads Γ i a Δ → j ≤ i → a = .bool ∧ ∃ b, xs[i-j]? = some b

def Trim (j : Nat) (xs : List Bool) : Coupling :=
  fun Γ Δ => Δ = Γ.take j ∧ Covered j xs Γ

variable {s : Schema} {xs : List Bool} {j n : Nat} {k : Kind}

theorem Reads.take (d : Reads Γ i a Δ) (small : i < j) :
    Reads (Γ.take j) i a (Δ.take j) := by
  induction d generalizing j with
  | here => cases j with
    | zero => omega
    | succ => exact .here
  | there _ ih => cases j with
    | zero => omega
    | succ => exact .there (ih (by omega))

theorem Reads.lookup (h : Reads Γ i a Δ) : Γ[i]? = some (some a) := by
  induction h with
  | here => rfl
  | there _ ih => exact ih

theorem Covered.keep (p : Covered j xs Γ) (h : Reads Γ i a Δ) : Covered j xs Δ := by
  obtain ⟨_,_,rest⟩ := h.hide (Split.canonical Δ).flip
  intro _ _ _ r le
  obtain ⟨_,read,_⟩ := r.frame rest.flip
  exact p read le

theorem Covered.inputs (s : Schema) (xs : List Bool) :
    Covered s.length xs (SourceData.inputs s xs.length) := by
  intro i a Δ read le
  have hit := read.lookup
  unfold SourceData.inputs at hit
  rw [List.getElem?_append_right (by simpa),List.length_map,List.getElem?_replicate] at hit
  split at hit
  · rename_i lt
    cases hit
    exact ⟨rfl,_,List.getElem?_eq_getElem lt⟩
  · contradiction

theorem fill_ok (j : Nat) (xs : List Bool) : Preserves (Trim j xs) (fill j xs) := by
  intro d A B i a C p h
  induction p generalizing i a C with
  | base ok =>
    obtain ⟨rfl,covered⟩ := ok
    refine ⟨C.take j,?_,.base ⟨rfl,covered.keep h⟩⟩
    rw [fill]
    split
    · exact .var (h.take (by assumption))
    · rename_i ge
      obtain ⟨rfl,b,hit⟩ := covered h (by omega)
      have eq := h.free rfl
      rw [eq,hit]
      exact .bool
  | up inner ih =>
    cases h with
    | here => exact ⟨_,.var .here,.up inner⟩
    | there r =>
      obtain ⟨_,typed,rel⟩ := ih r
      exact ⟨_,typed.weaken _,.up rel⟩

theorem Has.closed (d : Has (inputs s xs.length) e t Δ) :
    Has (inputs s 0) (close s xs e) t (Δ.take s.length) := by
  have start : Lift (Trim s.length xs) 0 (inputs s xs.length) (inputs s 0) := by
    refine .base ⟨?_,Covered.inputs s xs⟩
    simp [inputs]
  obtain ⟨_,typed,rel⟩ := d.act start
    (fun p q => p.1.trans q.1.symm) (fill_ok s.length xs)
  cases rel with
  | base ok => exact ok.1 ▸ typed

theorem inputs_opaque (s : Schema) : Opaque (inputs s 0) := by
  intro i a Δ h
  have hit := h.lookup
  simp only [inputs,List.replicate_zero,List.append_nil,List.getElem?_map,
    Option.map_eq_some_iff] at hit
  obtain ⟨_,_,same⟩ := hit
  cases same
  exact ⟨_,rfl⟩

theorem close_work (s : Schema) (xs : List Bool) (e : Term) : work (close s xs e) = work e := by
  apply work_act
  intro d i
  induction d generalizing i with
  | zero =>
    rw [fill]
    split
    · exact .var
    · cases xs[i-s.length]? with
      | none => exact .var
      | some => exact .bool
  | succ d ih => cases i with
    | zero => exact .var
    | succ j => exact (ih j).weaken

theorem close_eval (s : Schema) (xs : List Bool) (e : Term) :
    eval (args names s []) (close s xs e) = eval (args names s xs) e := by
  refine eval_act (σ := fill s.length xs) ?_ .start e
  intro d left right h i
  induction h generalizing i with
  | start =>
    rw [fill]
    split
    · rename_i lt
      simp only [eval,args,List.map_nil,List.append_nil]
      rw [List.getElem?_append_left (by simpa using lt)]
    · rename_i ge
      simp only [args,List.map_nil,List.append_nil]
      rw [List.getElem?_append_right (by simpa using Nat.le_of_not_gt ge),
        List.length_map,List.getElem?_map]
      cases xs[i-s.length]? with
      | none => simp [eval,List.getElem?_eq_none (Nat.le_of_not_gt ge)]
      | some => rfl
  | extend _ ih => cases i with
    | zero => rfl
    | succ j => rw [fill,eval_weaken,ih j]; rfl

theorem Value.at_slot (value : Value e) (typed : Has Γ e (.token k) Δ) :
    ∃ i, e = .var i := by
  cases typed with
  | var => exact ⟨_,rfl⟩
  | fst | snd | letIn | unpack | branch | casesOf => cases value

theorem endpoint {x : Nat} (unique : s.Nodup) (hit : s[i]? = some (x,k))
    (value : Value e) (typed : Has (inputs s 0) e (.token k) Δ)
    (result : eval (args names s []) e = some (.token ⟨k,x⟩)) : e = .var i := by
  obtain ⟨j,rfl⟩ := value.at_slot typed
  simp only [args,List.map_nil,List.append_nil,eval,List.getElem?_map,Option.map_eq_some_iff] at result
  obtain ⟨⟨y,l⟩,h,eq⟩ := result
  simp [names] at eq
  obtain ⟨rfl,rfl⟩ := eq
  obtain ⟨hi,ieq⟩ := List.getElem?_eq_some_iff.mp hit
  obtain ⟨hj,jeq⟩ := List.getElem?_eq_some_iff.mp h
  exact congrArg Term.var (unique.getElem_inj.mp (jeq.trans ieq.symm))

/-- One static slot works for every possible branch input. From each
    reachable expression there is a bounded path to that slot, and
    every value reached at any step count is exactly its variable. -/
theorem reduction (d : Has (inputs s n) e (.token k) Δ) (unique : s.Nodup) :
    ∃ (i x : Nat), s[i]? = some (x,k) ∧ pick s n e = some ⟨k,x⟩ ∧
      ∀ xs : List Bool, xs.length = n → ∀ {m v}, Path m (close s xs e) v →
        Has (inputs s 0) v (.token k) (Δ.take s.length) ∧
        (Value v → v = .var i) ∧ ∃ l, Path l v (.var i) ∧ m + l ≤ work e := by
  obtain ⟨i,x,hit,pickEq,answer⟩ := select d
  refine ⟨i,x,hit,pickEq,?_⟩
  intro xs len m v path
  have initial := Has.closed (xs := xs) (by rw [len]; exact d)
  have cur := path.preserve initial
  have env : Fits (inputs s 0) (args names s []) := inputs_fit names s []
  have read := (path.equal initial env).trans ((close_eval s xs e).trans (answer names xs len))
  refine ⟨cur,fun val => endpoint unique hit val cur read,?_⟩
  obtain ⟨l,w,tail,val⟩ := cur.normal (inputs_opaque s)
  have last := endpoint unique hit val (tail.preserve cur) ((tail.equal cur env).trans read)
  subst w
  refine ⟨l,tail,?_⟩
  have before := path.bound
  rw [close_work] at before
  have after := tail.bound
  omega

open SourceType (Consumer)
open SourceEntry (Supplies Inputs Definitions WellFormed History Linked start)
open Kernel (Gate Interface Port)
variable {C A V W : Type} {I : Interface V} {D : Definitions V} {X : Kernel.Context V}
  {g : Gate V W} {ambient : W → Prop} {u : Inputs V W} {Z : Port V}
  {slots : Installed.Slots} {q : Consumer C A V} {session : Option Sequence.Session}

theorem distinct (sup : Supplies X s slots u) : s.Nodup := by
  have p := sup.fresh
  simp only [LexicalOwnership.names,Inputs.row,OwnershipPlan.row,OwnershipPlan.origins,
    List.map_append,List.map_map,Function.comp_def] at p
  exact (List.nodup_append.mp p).1.of_map Prod.fst (fun _ _ ne eq => ne (congrArg Prod.fst eq))

/-- From one accepted instance to the running program. Even the
    empty source prefix has a path to the selected argument. After
    transfer the same owner relation is available at every cut. -/
theorem execution {σ : Slots e} (check : infer (inputs s n) e σ = some (.token k,Δ))
    (read : SourceEntry.Reads q.inspect)
    (body : SourceEntry.Derive I ((fun v => ∃ obs, q.encode obs = v)::X) ⟨[],session⟩
      (SourceEntry.surround q.frames q.body) Z)
    (exit : Z.finish.owned = []) (wf : WellFormed I D) (gate : g.Valid I ambient)
    (sup : Supplies X s slots u) (world : ambient u.clock.world) (loans : Lifetime.Loans) :
    ∃ (i x : Nat), s[i]? = some (x,k) ∧ pick s n e = some ⟨k,x⟩ ∧
      ∀ xs : List Bool, xs.length = n →
        let a := q.enter s u k x i
        let first := start (q.atName k x) u a
        (∀ {m v}, Path m (close s xs e) v →
          Has (inputs s 0) v (.token k) (Δ.take s.length) ∧
          (Value v → v = .var i) ∧ ∃ l, Path l v (.var i) ∧ m + l ≤ work e) ∧
        (∀ b, Entered e s u xs q k b ↔ b = a) ∧
        a.caller = OwnershipPlan.row u.owners (OwnershipPlan.origins (s.eraseIdx i)) ++ u.frame ∧
        Linked I D g ambient slots loans Z a first ∧
        ∀ {ls m}, History (I.frame a.inventory) D g loans first ls m →
          Linked I D g ambient slots loans Z a m := by
  have nd := distinct sup
  have typed := sound check
  obtain ⟨i,x,hx,pickX,steps⟩ := reduction typed nd
  obtain ⟨j,y,hy,pickY,boot⟩ := entry (slots := slots) typed read body exit wf gate loans
  cases Option.some.inj (pickX.symm.trans pickY)
  obtain ⟨hi,ieq⟩ := List.getElem?_eq_some_iff.mp hx
  obtain ⟨hj,jeq⟩ := List.getElem?_eq_some_iff.mp hy
  have same : i = j := nd.getElem_inj.mp (ieq.trans jeq.symm)
  subst j
  refine ⟨i,_,hx,pickX,?_⟩
  intro flags len
  obtain ⟨unique,caller,linked⟩ := boot sup world flags len
  exact ⟨steps flags len,unique,caller,linked,fun h => linked.after wf gate h⟩

theorem route (xs : List Bool) (len : xs.length = 1) :
    ∃ l, Path l (close SourceType.Calls.schema xs Test.route) (.var 2) ∧ l ≤ 3 := by
  have nd : SourceType.Calls.schema.Nodup := by decide
  obtain ⟨i,x,hit,which,step⟩ := reduction (sound Test.admitted.1) nd
  cases Option.some.inj (Test.admitted.2.symm.trans which)
  obtain ⟨hi,ieq⟩ := List.getElem?_eq_some_iff.mp hit
  have same : i = 2 := (nd.getElem_inj (hi := hi) (j := 2) (hj := by decide)).mp ieq
  subst i
  obtain ⟨l,h,cost⟩ := (step xs len .refl).2.2
  exact ⟨l,h,by rw [Nat.zero_add] at cost; exact cost⟩

#koto_audit Reads.take
#koto_audit Reads.lookup
#koto_audit Covered.keep
#koto_audit Covered.inputs
#koto_audit fill_ok
#koto_audit Has.closed
#koto_audit inputs_opaque
#koto_audit close_work
#koto_audit close_eval
#koto_audit Value.at_slot
#koto_audit endpoint
#koto_audit reduction
#koto_audit distinct
#koto_audit execution
#koto_audit route

end Koto.SourceData
