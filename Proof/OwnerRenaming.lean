import Proof.GraphAdmission
import Proof.EndpointBehavior

/-! Transport an endpoint typing derivation across physical substitutions while
    retaining the caller's order of resource declarations. -/
namespace Koto.OwnerRenaming

open Sequence (Action Resource State Result)
open Surface (Typed)

/-- A physical assignment changes the operand of each release. -/
def action (f : Resource → Resource) : Action → Action
  | .release r => .release (f r)
  | .send v => .send v
  | .recv t => .recv t
  | .close => .close

def program (f : Resource → Resource) : Surface.Program → Surface.Program
  | .pure e => .pure e
  | .action a p => .action (action f a) (program f p)
  | .send e p => .send e (program f p)
  | .receive t name p => .receive t name (program f p)
  | .define n e p => .define n e (program f p)
  | .branch e y n => .branch e (program f y) (program f n)

def ledger (order : List Resource) (f : Resource → Resource) (live : List Resource) :=
  order.filter (fun r => decide (r ∈ live.map f))

def state (order : List Resource) (f : Resource → Resource) (s : State) : State :=
  {s with owned := ledger order f s.owned}

def result (order : List Resource) (f : Resource → Resource) (out : Result) : Result :=
  {out with state := state order f out.state}

private theorem erase_ledger {order live : List Resource} (orderOK : order.Nodup)
    (unique : live.Nodup) (inject : ∀ ⦃a b⦄, f a = f b → a = b) (r : Resource) :
    (ledger order f live).erase (f r) = ledger order f (live.erase r) := by
  have uniq : (ledger order f live).Nodup := List.filter_sublist.nodup orderOK
  rw [uniq.erase_eq_filter (f r)]
  unfold ledger
  rw [List.filter_filter]
  apply List.filter_congr
  intro x _
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq, List.mem_map, unique.mem_erase_iff]
  constructor
  · rintro ⟨ne, a, mem, rfl⟩
    exact ⟨a,⟨fun e => ne (congrArg f e),mem⟩,rfl⟩
  · rintro ⟨a,⟨ne,mem⟩,rfl⟩
    exact ⟨fun e => ne (inject e),a,mem,rfl⟩

private theorem substep {a : Action} {s mid : State} (v : a.Valid s mid) : mid.owned.Sublist s.owned := by
  cases v with
  | release => exact List.erase_sublist
  | send | recv | close => exact List.Sublist.refl _

private theorem valid {a : Action} {s mid : State} (v : a.Valid s mid) (fresh : order.Nodup) (unique : s.owned.Nodup)
    (covers : s.owned.map f ⊆ order) (inject : ∀ ⦃a b⦄, f a = f b → a = b) :
    (action f a).Valid (state order f s) (state order f mid) := by
  cases v with
  | release h =>
    have member := List.mem_map_of_mem (f := f) h
    have live : _ ∈ ledger order f _ := List.mem_filter.mpr ⟨covers member,decide_eq_true member⟩
    unfold action state
    rw [← erase_ledger fresh unique inject]
    exact .release live
  | send => exact .send
  | recv => exact .recv
  | close => exact .close

private theorem subresult (d : Typed forbidden ctx p s out) : out.state.owned.Sublist s.owned := by
  induction d with
  | pure => exact List.Sublist.refl _
  | action v _ ih | send _ v _ ih | receive _ v _ ih => exact ih.trans (substep v)
  | define _ _ _ ih => exact ih
  | branch _ _ _ ih _ => exact ih

/-- The representative derivation supplies the exact ordered result of every
    injective physical instance covered by the chosen caller ledger. -/
theorem transport (d : Typed forbidden ctx p s out) (fresh : order.Nodup)
    (unique : s.owned.Nodup) (covers : s.owned.map f ⊆ order)
    (inject : ∀ ⦃a b⦄, f a = f b → a = b) :
    Typed forbidden ctx (program f p) (state order f s) (result order f out) := by
  induction d with
  | pure ty => exact .pure ty
  | define free t _ ih => exact .define free t (ih unique covers)
  | branch b _ _ iy ino => exact .branch b (iy unique covers) (ino unique covers)
  | action v _ ih =>
    exact .action (valid v fresh unique covers inject)
      (ih ((substep v).nodup unique) (List.Subset.trans ((substep v).map f).subset covers))
  | send t v _ ih =>
    exact .send t (valid v fresh unique covers inject)
      (ih ((substep v).nodup unique) (List.Subset.trans ((substep v).map f).subset covers))
  | receive free v _ ih =>
    exact .receive free (valid v fresh unique covers inject)
      (ih ((substep v).nodup unique) (List.Subset.trans ((substep v).map f).subset covers))

private theorem recover {xs ys : List Resource} (sub : xs.Sublist ys) (fresh : ys.Nodup) :
    ys.filter (fun a => decide (a ∈ xs)) = xs := by
  induction sub with
  | slnil => rfl
  | cons a sub ih =>
    have h := List.nodup_cons.mp fresh
    have absent : a ∉ _ := fun mem => h.1 (sub.subset mem)
    simp [absent,ih h.2]
  | @cons_cons xs ys a sub ih =>
    have h := List.nodup_cons.mp fresh
    simp only [List.filter_cons, List.mem_cons_self, decide_true, ite_true, List.cons.injEq, true_and]
    calc
      _ = ys.filter (fun x => decide (x ∈ xs)) := by
        apply List.filter_congr
        intro x mem
        have diff : x ≠ a := fun e => h.1 (e ▸ mem)
        simp [diff]
      _ = xs := ih h.2

private theorem exact_ledger {order xs : List Resource} (sub : xs.Sublist order)
    (fresh : order.Nodup) (covered : xs.map f ⊆ order) :
    ledger order f xs = xs ↔ ∀ r, r ∈ xs.map f ↔ r ∈ xs := by
  constructor
  · intro eq r
    have mem : r ∈ ledger order f xs ↔ r ∈ xs.map f := by
      simp only [ledger,List.mem_filter,decide_eq_true_eq]
      exact ⟨And.right, fun h => ⟨covered h,h⟩⟩
    rw [eq] at mem
    exact mem.symm
  · intro same
    calc
      ledger order f xs = order.filter (fun r => decide (r ∈ xs)) :=
        List.filter_congr (fun r _ => by simp only [same])
      _ = xs := recover sub fresh

/-- A permutation can change every local release operand while preserving the
    identical ordered return contract. Exactly the *set* of survivors must be
    invariant; the caller supplies their order. -/
theorem same_contract_iff {s : State} {out : Result} (accepted : Surface.check p forbidden s = some out)
    (inject : ∀ ⦃a b⦄, f a = f b → a = b)
    (initial : ∀ r, r ∈ s.owned.map f ↔ r ∈ s.owned) :
    Surface.check (program f p) forbidden s = some out ↔
      ∀ r, r ∈ out.state.owned.map f ↔ r ∈ out.state.owned := by
  obtain ⟨fresh,typed⟩ := Surface.check_iff.mp accepted
  have contains : s.owned.map f ⊆ s.owned := fun {r} hr => (initial r).mp hr
  have start : state s.owned f s = s := by
    have eq := (exact_ledger (List.Sublist.refl _) fresh contains).mpr initial
    cases s
    simp_all [state]
  have changed := transport typed fresh fresh contains inject
  rw [start] at changed
  have known := Surface.check_iff.mpr ⟨fresh,changed⟩
  rw [known, Option.some.injEq]
  have sub := subresult typed
  have stop := exact_ledger sub fresh (List.Subset.trans (sub.map f).subset contains)
  obtain ⟨ty,⟨owned,session⟩⟩ := out
  simpa [result,state] using stop

def closedProgram (f : Resource → Resource) : Branch.Program → Branch.Program
  | .pure v => .pure v
  | .seq a p => .seq (action f a) (closedProgram f p)
  | .receive y n => .receive (closedProgram f y) (closedProgram f n)

/-- Specialization retains every receive edge and physical offer under the
    caller's actual assignment. Scalar values and control are unchanged. -/
theorem specializes (f : Resource → Resource) (p : Surface.Program) (env : Surface.Env) :
    Surface.specialize (program f p) env = (Surface.specialize p env).map (closedProgram f) := by
  induction p generalizing env with
  | pure e => cases h : e.eval env <;> simp [program,Surface.specialize,closedProgram,h]
  | action a p ih =>
    cases h : Surface.specialize p env <;> simp [program,Surface.specialize,ih,h,closedProgram]
  | send e p ih =>
    cases h : e.eval env <;> simp [program,Surface.specialize,ih,h]
    cases z : Surface.specialize p env <;> rfl
  | define x e p ih =>
    cases h : e.eval env <;> simp [program,Surface.specialize,ih,h]
  | branch e y n iy ino =>
    cases h : e.eval env with
    | none => simp [program,Surface.specialize,h]
    | some v => cases v with
      | unit => simp [program,Surface.specialize,h]
      | bool b => cases b <;> simp [program,Surface.specialize,h,iy,ino]
  | receive t x p ih =>
    cases t with
    | unit =>
      cases h : Surface.specialize p ((x,.unit)::env) <;>
        simp [program,Surface.specialize,ih,h,closedProgram,action]
    | bool =>
      cases y : Surface.specialize p ((x,.bool true)::env) <;>
        cases n : Surface.specialize p ((x,.bool false)::env) <;>
        simp [program,Surface.specialize,ih,y,n,closedProgram]

theorem depth (f : Resource → Resource) (p : Branch.Program) :
    (closedProgram f p).depth = p.depth := by
  induction p <;> simp_all [closedProgram,Branch.Program.depth]

/-- The physical operands reachable through any committed reply history. -/
def operands : Branch.Program → List Resource
  | .pure _ => []
  | .seq (.release r) p => r :: operands p
  | .seq _ p => operands p
  | .receive y n => operands y ++ operands n

private theorem same_closed (p : Branch.Program) (agree : ∀ r ∈ operands p, f r = g r) :
    closedProgram f p = closedProgram g p := by
  induction p with
  | pure => rfl
  | seq a p ih =>
    cases a with
    | release r =>
      have h := agree r List.mem_cons_self
      simp only [closedProgram,action,h,ih (fun s hs => agree s (List.mem_cons_of_mem _ hs))]
    | send | recv | close => simp only [closedProgram,ih agree,action]
  | receive y n iy ino =>
    simp only [closedProgram,iy (fun r hr => agree r (List.mem_append_left _ hr)),
      ino (fun r hr => agree r (List.mem_append_right _ hr))]

/-- Physical behavior agrees exactly on pointwise equality at the reachable
    release operands. This also covers the two encodings of a Boolean receive. -/
theorem same_behavior_iff (p : Branch.Program) (f g : Resource → Resource) :
    EndpointBehavior.normal (closedProgram f p) = EndpointBehavior.normal (closedProgram g p) ↔
      ∀ r ∈ operands p, f r = g r := by
  refine ⟨?_, fun h => congrArg EndpointBehavior.normal (same_closed p h)⟩
  intro same
  induction p with
  | pure => simp [operands]
  | seq a p ih =>
    have next := ih (EndpointBehavior.same_next same true)
    cases a with
    | release r =>
      have head : f r = g r := by
        simpa [closedProgram,action,HandlerCut.frontier] using EndpointBehavior.same_frontier same
      intro s hs
      rcases List.mem_cons.mp hs with rfl | tail
      · exact head
      · exact next s tail
    | send | recv | close => exact next
  | receive y n iy ino =>
    have left := iy (by simpa [closedProgram,EndpointBehavior.next] using EndpointBehavior.same_next same true)
    have right := ino (by simpa [closedProgram,EndpointBehavior.next] using EndpointBehavior.same_next same false)
    exact fun r hr => (List.mem_append.mp hr).elim (left r) (right r)

private def buffer (n : Nat) : Resource := ⟨.buffer,n⟩
private def swap (r : Resource) : Resource :=
  if r = buffer 0 then buffer 1 else if r = buffer 1 then buffer 0 else r
private def releaseBoth : Surface.Program :=
  .action (.release (buffer 0)) (.action (.release (buffer 1)) (.pure (.literal .unit)))

theorem return_equal_offer_differs :
    Surface.check releaseBoth [] ⟨[buffer 0,buffer 1],none⟩ = some ⟨.unit,⟨[],none⟩⟩ ∧
    Surface.check (program swap releaseBoth) [] ⟨[buffer 0,buffer 1],none⟩ = some ⟨.unit,⟨[],none⟩⟩ ∧
    HandlerCut.frontier (GraphAdmission.closed releaseBoth) ≠
      HandlerCut.frontier (GraphAdmission.closed (program swap releaseBoth)) := by decide

end Koto.OwnerRenaming
