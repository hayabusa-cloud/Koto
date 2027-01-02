import Proof.OwnershipPlan
import Proof.GuardRead
import Proof.KernelEntry

/-! A lexical argument supplies one guarded owner. Its reads select the
    ordinary substitution. The unique move installs the release outside
    the surrounding binds and delimiters. -/
namespace Koto.OwnedContext
open Sequence (Resource State Session)
open Kernel
open Installed (Slots Host)
variable {C A V W : Type} {I : Interface V} {P : Program V} {g : Gate V W}
  {ambient : W → Prop} {slots : Slots} {loans : Lifetime.Loans}
  {Z X : Port V} {r : Resource} {rs : List Resource}

/-- The tail of a bind can use the same open context as the hole. -/
inductive Surround (I : Interface V) (Γ : Context V) (X : Port V) : Stack V → Port V → Prop where
  | nil : Surround I Γ X [] X
  | bind : Surround I Γ X ks Y →
      Typed I (Y.result :: Γ) Y.effects Y.finish q B t →
      Surround I Γ X (.bind q :: ks) ⟨Y.effects,B,t⟩
  | handle : Surround I Γ X ks (I.region h).inside → Sub (I.region h).outside.effects d →
      Surround I Γ X (.handler h :: ks)
        ⟨d,(I.region h).outside.result,(I.region h).outside.finish⟩
  | weaken : Surround I Γ X ks Y → Sub Y.effects d →
      Surround I Γ X ks { Y with effects := d }

theorem Surround.plug (around : Surround I Γ X ks Z)
    (body : Typed I Γ X.effects s p X.result X.finish) :
    Typed I Γ Z.effects s (Kernel.plug ks p) Z.result Z.finish := by
  induction around with
  | nil => exact body
  | bind _ tail ih => exact .bind ih tail
  | handle _ row ih => exact .handle ih row
  | weaken _ row ih => exact ih.weaken row

/-- After any sequence of nonescaping reads the move still transfers
    the original carrier. The environment used after closing is arbitrary. -/
theorem project {b : GuardRead.Body C A Resource} (reads : GuardRead.Typed .name b)
    (x env : GuardRead.Guard C A Resource) :
    GuardRead.Typed (.focus x.focus) (b.subst true x) ∧
    (b.subst true x).run env = ((b.run x).1,x) := by
  refine ⟨GuardRead.substitution x reads,?_⟩
  rw [GuardRead.observations]
  suffices (b.run x).2 = x by exact Prod.ext rfl this
  generalize eq : GuardRead.Slot.name = s at reads
  induction reads with
  | give move => subst s; cases move; rfl
  | read test _ ih => subst s; exact ih _

/-- Erasure to a list of physical identities changes only the position
    of the selected owner. The residual itself remains in source order. -/
theorem split {e : LexicalOwnership.Term (.resource k)} {input : LexicalOwnership.Row}
    (d : LexicalOwnership.Eval .lexical input e (.token n) out []) :
    ((⟨k,n⟩ : Resource) :: out.map Prod.snd).Perm (input.map Prod.snd) ∧
    out.Sublist input := by
  refine ⟨List.perm_iff_count.mpr ?_,OwnershipPlan.residual_sublist d⟩
  intro a
  simpa [LexicalOwnership.count,LexicalOwnership.weight,List.count_cons,Nat.add_comm]
    using (d.conserves a).symm

def exitPort (I : Interface V) (Z : Port V) (r : Resource) (rs : List Resource) : Port V :=
  ⟨frameRow Z.effects (r :: rs),I.reply (.release r),⟨rs,Z.finish.session⟩⟩

/-- Type the release only after leaving the neutral context. In
    particular, the handler's local derivation cannot use the owner. -/
theorem enclose (typed : Typed I [] Z.effects ⟨[],σ⟩ p Z.result Z.finish)
    (neutral : Z.finish.owned = []) (r : Resource) (rs : List Resource) :
    Typed (I.frame (r :: rs)) [] (exitPort I Z r rs).effects ⟨r :: rs,σ⟩
      (.bind p (.action (.release r))) (exitPort I Z r rs).result (exitPort I Z r rs).finish := by
  refine .bind (typed.frame (r :: rs)) (.action ?_)
  have valid := Sequence.Action.Valid.release (s := Z.finish.session)
    (show r ∈ r :: rs from .head _)
  simpa [Sequence.State.frame,neutral,exitPort] using valid

/-- This invariant remembers where the permission is, even when the
    execution has no return. Only the outer release can change the list. -/
inductive Pending (I : Interface V) (Z : Port V) (r : Resource) (rs : List Resource) :
    Focus V → List Resource → Prop where
  | active : Typed I [] Z.effects ⟨[],σ⟩ p Z.result Z.finish →
      Pending I Z r rs (.active (.bind p (.action (.release r)))) (r :: rs)
  | parked : I.input o a → Z.effects o ⟨[],σ⟩ → Hole I ks (I.answer o) ⟨[],σ⟩ Z →
      Pending I Z r rs (.parked o a (.bind (.action (.release r)) :: ks)) (r :: rs)
  | release : Pending I Z r rs (.active (.action (.release r))) (r :: rs)
  | done : Pending I Z r rs (.active (.ret a)) rs

private theorem host_held {h j : Host}
    (obs : Installed.observe loans h (.host e) = some j) : j.held = h.held := by
  simp only [Installed.observe] at obs
  split at obs
  · obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp obs
    rfl
  · contradiction

private theorem poll_neutral {h j : Host} {a : Sequence.Action}
    (valid : a.Valid ⟨[],σ⟩ u)
    (obs : Installed.observe loans h (.poll a ⟨⟨n,.ok⟩,b⟩) = some j) :
    j.held = h.held ∧ u.owned = [] := by
  simp only [Installed.observe, ite_true] at obs
  obtain ⟨l,_,rfl⟩ := Option.map_eq_some_iff.mp obs
  cases valid with
  | release mem => cases mem
  | send | recv | close => exact ⟨rfl,rfl⟩

theorem Pending.step {m n : Node V W} (checked : Checked I P) (gate : g.Valid I ambient)
    (world : ambient m.time.world) (status : Pending I Z r rs m.focus m.host.held)
    (move : Move P g loans m l n) : Pending I Z r rs n.focus n.host.held := by
  cases move with
  | host obs =>
    simp only [host_held obs]
    exact status
  | reduce step =>
    simp only at status ⊢
    generalize Installed.Host.held _ = held at status ⊢
    cases status with
    | active body =>
      cases step with
      | bind inner => exact .active (preservation checked body inner)
      | beta _ => exact .release
    | release | done => cases step
  | save seen =>
    simp only at status ⊢
    generalize Installed.Host.held _ = held at status ⊢
    cases status with
    | active body =>
      cases seen with
      | bind inner =>
        obtain ⟨arg,row,hole⟩ := inner.cut checked body
        exact .parked arg row hole
    | release | done => cases seen
  | resume ext passed =>
    simp only at status ⊢
    generalize Installed.Host.held _ = held at status ⊢
    cases status with
    | parked arg _ hole =>
      exact .active (hole [] _ (.lit (gate.answer _ _ _ _ (gate.extend _ _ world ext) arg passed)))
  | poll offer obs =>
    rename_i reply _ _
    rcases reply with ⟨⟨count,ctrl⟩,b⟩
    by_cases eq : ctrl = .ok
    · subst ctrl
      simp only [deliver,ite_true]
      simp only at status
      generalize old : Installed.Host.held _ = held at status
      cases status with
      | active body =>
        cases offer with
        | bind inner =>
          obtain ⟨⟨_,u⟩,valid,hole⟩ := inner.cut body
          obtain ⟨same,empty⟩ := poll_neutral valid obs
          simp only at empty
          subst_vars
          rw [same,old]
          exact .active (hole [] _ (.lit (checked.reply _ b)))
      | release =>
        cases offer
        simp only [Installed.observe, ite_true] at obs
        obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp obs
        simp only [old,List.erase_cons_head]
        exact .done
      | done => cases offer
    · simp [Installed.observe,eq] at obs
      subst_vars
      simpa [deliver,eq] using status

/-- The same assertion can be used at the next step, including at an
    operation cut. Both components describe the very same node. -/
structure Residual (I : Interface V) (ambient : W → Prop) (slots : Slots)
    (loans : Lifetime.Loans) (Z : Port V) (r : Resource) (rs : List Resource)
    (m : Node V W) : Prop where
  unique : (r :: rs).Nodup
  safe : Safe (I.frame (r :: rs)) ambient slots loans (r :: rs) (exitPort I Z r rs) m
  pending : Pending I Z r rs m.focus m.host.held

theorem Residual.step (ok : Residual I ambient slots loans Z r rs m)
    (checked : Checked I P) (gate : g.Valid I ambient) (move : Move P g loans m l n) :
    Residual I ambient slots loans Z r rs n :=
  ⟨ok.unique,move.preserves (checked.frame _) ⟨gate.extend,gate.answer⟩ ok.safe,
    ok.pending.step checked gate ok.safe.1 move⟩

theorem Residual.run (ok : Residual I ambient slots loans Z r rs m)
    (checked : Checked I P) (gate : g.Valid I ambient)
    (ran : execute P g loans m ls = some n) :
    Residual I ambient slots loans Z r rs n ∧ Frontier P g loans (exitPort I Z r rs) n ∧
    Installed.replay loans m.host (ls.flatMap Label.events) = some n.host := by
  have trace := (execute_iff (checked.frame _) ⟨gate.extend,gate.answer⟩ ok.safe).mp ran
  suffices final : Residual I ambient slots loans Z r rs n from
    ⟨final,final.safe.frontier,trace.account.2.2⟩
  clear ran
  induction trace with
  | nil => exact ok
  | cons move _ ih => exact ih (ok.step checked gate move)

def Returned : Focus V → Prop
  | .active (.ret _) => True
  | _ => False

theorem Pending.held {held : List Resource} (status : Pending I Z r rs f held) :
    (Returned f ∧ held = rs) ∨ (¬Returned f ∧ held = r :: rs) := by
  cases status <;> simp [Returned]

private theorem singleton {xs : List Resource} (unique : xs.Nodup) (mem : r ∈ xs)
    (only : ∀ a ∈ xs, a = r) : xs = [r] := by
  cases xs with
  | nil => cases mem
  | cons a xs =>
    obtain rfl := only a (.head _)
    have rest : xs = [] := List.eq_nil_iff_forall_not_mem.mpr fun b h =>
      (List.nodup_cons.mp unique).1 (only b (.tail _ h) ▸ h)
    rw [rest]

/-- A return retires precisely the moved resource. Every other prefix
    retains it. Even live loans remain covered by held resources. -/
theorem Residual.account (ok : Residual I ambient slots loans Z r rs m) :
    ((Returned m.focus ∧ m.host.held = rs ∧ m.host.ledger.retired = [r]) ∨
     (¬Returned m.focus ∧ m.host.held = r :: rs ∧ m.host.ledger.retired = [])) ∧
    ∀ q ∈ m.host.ledger.live, ∀ a ∈ loans q, a ∈ m.host.held := by
  obtain ⟨_,s,phys,_⟩ := ok.safe
  refine ⟨?_,phys.held.symm ▸ phys.owned⟩
  have inside : ∀ a ∈ m.host.ledger.retired, a ∈ r :: rs :=
    fun a mem => (phys.partition.1 a).mpr (.inr mem)
  rcases ok.pending.held with ⟨done,held⟩ | ⟨waiting,held⟩
  · refine .inl ⟨done,held,?_⟩
    have only : ∀ a ∈ m.host.ledger.retired, a = r := by
      intro a mem
      exact (List.mem_cons.mp (inside a mem)).resolve_right fun h =>
        phys.partition.2 a (held.symm ▸ h) mem
    have fresh := (List.nodup_cons.mp ok.unique).1
    have mem := ((phys.partition.1 r).mp (.head _)).resolve_left (by rw [held]; exact fresh)
    exact singleton phys.valid.2.2.2 mem only
  · refine .inr ⟨waiting,held,List.eq_nil_iff_forall_not_mem.mpr ?_⟩
    intro a mem
    exact phys.partition.2 a (held.symm ▸ inside a mem) mem

/-- Only observations reach the substitution. The transferred carrier
    supplies both the installed identity and its final release. -/
def start (p : Term V) (ρ : List A → Nat → Atom V)
    (arg : List A × GuardRead.Guard C A Resource) (rs : List Resource) (t : Clock W) :
    Node V W :=
  ⟨.active (.bind (p.sub (ρ arg.1)) (.action (.release arg.2.focus))),t,
    ⟨arg.2.focus :: rs,{}⟩⟩

open OwnershipPlan (Assignment origins row compile leftover)

/-- From source origins to every executable prefix. The result includes
    the lexical complement, the exact reads and move, and the invariant
    needed to continue from the cut without reevaluating the argument. -/
theorem sound {e : LexicalOwnership.Term (.resource k)} {b : GuardRead.Body C A Resource}
    (compiled : compile e schema = some ⟨.token x,out,[]⟩)
    (σ : Assignment) (extra : List Resource)
    (unique : ((row σ (origins schema)).map Prod.snd ++ extra).Nodup)
    (fits : Installed.fits slots ((row σ (origins schema)).map Prod.snd ++ extra))
    (policy : C → A) (env : GuardRead.Guard C A Resource) (reads : GuardRead.Typed .name b)
    {ρ : List A → Nat → Atom V} (args : ∀ obs, Assign Γ [] (ρ obs))
    (body : Typed I Γ X.effects ⟨[],session⟩ p X.result X.finish)
    (around : Surround I Γ X ks Z) (neutral : Z.finish.owned = [])
    (checked : Checked I P) (gate : g.Valid I ambient) {t : Clock W} (world : ambient t.world) :
    let r : Resource := ⟨k,σ k x⟩
    let owner : GuardRead.Guard C A Resource := ⟨policy,r⟩
    let arg := (b.subst true owner).run env
    let rs := (row σ out).map Prod.snd ++ extra
    let first := start (plug ks p) ρ arg rs t
    LexicalOwnership.Eval .lexical (row σ (origins schema)) e (.token r.name) (row σ out) [] ∧
    leftover (row σ (origins schema)) (.token (k := k) r.name) [] = row σ out ∧
    GuardRead.Typed (.focus r) (b.subst true owner) ∧ arg = ((b.run owner).1,owner) ∧
    ∀ ls n, execute P g loans first ls = some n →
      Residual I ambient slots loans Z r rs n ∧ Frontier P g loans (exitPort I Z r rs) n ∧
      Installed.replay loans first.host (ls.flatMap Label.events) = some n.host := by
  intro r owner arg rs first
  have eval : LexicalOwnership.Eval .lexical (row σ (origins schema)) e
      (.token r.name) (row σ out) [] :=
    (OwnershipPlan.instantiate compiled σ _).mpr rfl
  have perm : (r :: rs).Perm ((row σ (origins schema)).map Prod.snd ++ extra) :=
    (split eval).1.append_right extra
  have wf := perm.nodup_iff.mpr unique
  have layout : Installed.fits slots (r :: rs) := fun a h => fits a (perm.mem_iff.mp h)
  obtain ⟨closed,moved⟩ := project reads owner env
  refine ⟨eval,OwnershipPlan.recover_residual eval (List.nodup_append.mp unique).1,closed,moved,?_⟩
  have initial : Residual I ambient slots loans Z r rs first := by
    have core := (around.plug body).sub (args (b.run owner).1)
    unfold first arg
    rw [moved]
    exact ⟨wf,⟨world,⟨r :: rs,session⟩,Physical.start (s := ⟨r :: rs,session⟩) wf layout,
      enclose core neutral r rs⟩,
      .active core⟩
  exact fun _ _ ran => initial.run checked gate ran

end Koto.OwnedContext
