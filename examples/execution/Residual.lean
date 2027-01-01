import Broadcast
import History

/-! Decide the possible lengths of pending work after a visible history.
    Try the event first. Reducing to a stable node after every event would
    erase the work that a concurrent completion can leave pending. -/
namespace Koto.Kernel.Internal.Residual
open Koto.Observation Koto.Observation.Inspection Koto.Observation.Broadcast

variable {V W : Type} {P : Program V} {g : Gate V W} {loans : Lifetime.Loans}
  {x u v y : Node V W} {e : Label V W} {es : List (Label V W)} {n k : Nat}

local notation "S" => machine P g loans

private def act (P : Program V) (g : Gate V W) (loans : Lifetime.Loans)
    (x : Node V W) (e : Label V W) : Option (Node V W) :=
  match e with
  | .silent => none
  | _ => advance P g loans x e

private theorem act_iff : act P g loans x e = some y ↔ (S).act x e y := by
  cases e <;> simp [act,machine]

def seek (P : Program V) (g : Gate V W) (loans : Lifetime.Loans)
    (e : Label V W) : Nat → Node V W → Option (Node V W)
  | 0, x => act P g loans x e
  | k+1, x =>
    match act P g loans x e with
    | some y => some y
    | none => (advance P g loans x .silent).bind (seek P g loans e k)

private theorem ready (a : (S).act x e y) : seek P g loans e k x = some y := by
  have h := act_iff.mpr a
  cases k <;> simp [seek,h]

private theorem sound (ok : seek P g loans e k x = some y) :
    ∃ z, Later S x z ∧ (S).act z e y := by
  induction k generalizing x with
  | zero => exact ⟨_,⟨0,.nil⟩,act_iff.mp ok⟩
  | succ k ih =>
    rw [seek] at ok
    cases now : act P g loans x e with
    | some z =>
      rw [now] at ok
      cases ok
      exact ⟨_,⟨0,.nil⟩,act_iff.mp now⟩
    | none =>
      rw [now] at ok
      obtain ⟨_,s,rest⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨_,⟨_,tail⟩,a⟩ := ih rest
      exact ⟨_,⟨_,.cons s tail⟩,a⟩

private theorem earliest (delay : Delay S x n u) (le : n ≤ k) (a : (S).act u e v) :
    ∃ y, seek P g loans e k x = some y ∧ Later S y v := by
  induction delay generalizing k with
  | nil => exact ⟨_,ready a,0,.nil⟩
  | @cons x y n _ step rest ih =>
    cases k with
    | zero => omega
    | succ k =>
      cases now : act P g loans x e with
      | none =>
        obtain ⟨_,eq,path⟩ := ih (k := k) (by omega) a
        change advance P g loans x .silent = some y at step
        exact ⟨_,by simp [seek,now,step,eq],path⟩
      | some z =>
        obtain ⟨_,next,path⟩ := follow commutes ⟨_,.cons step rest⟩ (act_iff.mp now)
        cases commutes.next next a
        exact ⟨_,ready (act_iff.mp now),path⟩

def scan (P : Program V) (g : Gate V W) (loans : Lifetime.Loans)
    (k : Nat) (x : Node V W) (es : List (Label V W)) : Option (Node V W) :=
  es.foldl (fun o e => o.bind (seek P g loans e k)) (some x)

private theorem extend (cut : Cut S x es u) (path : Later S u v) : Cut S x es v := by
  obtain ⟨_,delay⟩ := path
  induction delay with
  | nil => exact cut
  | cons step _ ih => exact ih (cut.silent step)

private theorem scanned (h : scan P g loans k x es = some y) : Cut S x es y := by
  have run (ds : List (Label V W)) {seen o} (pre : ∀ z, o = some z → Cut S x seen z)
      (ok : ds.foldl (fun q e => q.bind (seek P g loans e k)) o = some y) :
      Cut S x (seen ++ ds) y := by
    induction ds generalizing seen o with
    | nil => simpa using pre y ok
    | cons b ds ih =>
      have next : ∀ z, o.bind (seek P g loans b k) = some z → Cut S x (seen ++ [b]) z := by
        intro z eq
        obtain ⟨_,saved,moved⟩ := Option.bind_eq_some_iff.mp eq
        obtain ⟨_,path,a⟩ := sound moved
        exact (extend (pre _ saved) path).event a
      simpa using ih next ok
  exact run es (seen := []) (o := some x) (by intro z eq; cases eq; exact .start) h

/-- One stored node represents every cut, including histories ending
    in a physical event interleaved with a pending source reduction. -/
theorem cut_iff (bound : Bounded S x k) :
    Cut S x es v ↔ ∃ y, scan P g loans k x es = some y ∧ Later S y v := by
  constructor
  · intro cut
    induction cut with
    | start => exact ⟨_,rfl,0,.nil⟩
    | silent _ step ih =>
      obtain ⟨_,eq,path⟩ := ih
      exact ⟨_,eq,path.trans ⟨1,.cons step .nil⟩⟩
    | event _ a ih =>
      obtain ⟨_,eq,_,delay⟩ := ih
      obtain ⟨_,h,path⟩ := earliest delay (bound (scanned eq) delay) a
      unfold scan at eq
      exact ⟨_,by simp [scan,List.foldl_append,eq,h],path⟩
  · rintro ⟨_,eq,path⟩
    exact extend (scanned eq) path

def depth (P : Program V) (g : Gate V W) (loans : Lifetime.Loans) :
    Nat → Node V W → Nat
  | 0, _ => 0
  | k+1, x =>
    match advance P g loans x .silent with
    | none => 0
    | some y => depth P g loans k y + 1

/-- A refusal is distinct from a successful history with zero pending steps. -/
def lookup (P : Program V) (g : Gate V W) (loans : Lifetime.Loans) (k : Nat)
    (x : Node V W) (es : List (Label V W)) : Option Nat :=
  (scan P g loans k x es).map (depth P g loans k)

private theorem depth_iff (limit : ∀ {i z}, Delay S x i z → i ≤ k) :
    n ≤ depth P g loans k x ↔ ∃ y, Delay S x n y := by
  induction k generalizing n x with
  | zero =>
    constructor
    · intro le
      have : n = 0 := Nat.eq_zero_of_le_zero le
      exact this.symm ▸ ⟨x,.nil⟩
    · rintro ⟨_,d⟩
      exact limit d
  | succ k ih =>
    cases n with
    | zero => exact iff_of_true (Nat.zero_le _) ⟨x,.nil⟩
    | succ n =>
      rw [depth]
      constructor
      · cases eq : advance P g loans x .silent with
        | none => simp
        | some y =>
          intro le
          have bound : ∀ {i z}, Delay S y i z → i ≤ k :=
            fun d => Nat.le_of_succ_le_succ (limit (.cons eq d))
          obtain ⟨_,d⟩ := (ih (x := y) bound).mp (Nat.le_of_succ_le_succ le)
          exact ⟨_,.cons eq d⟩
      · rintro ⟨_,d⟩
        cases d with
        | @cons _ y _ _ step rest =>
          have bound : ∀ {i z}, Delay S y i z → i ≤ k :=
            fun p => Nat.le_of_succ_le_succ (limit (.cons step p))
          change advance P g loans x .silent = some y at step
          rw [step]
          exact Nat.succ_le_succ ((ih bound).mpr ⟨_,rest⟩)

theorem lookup_iff (bound : Bounded S x k) :
    profile S x es n ↔ ∃ m, lookup P g loans k x es = some m ∧ n ≤ m := by
  constructor
  · rintro ⟨u,v,cut,delay⟩
    obtain ⟨z,eq,i,path⟩ := (cut_iff bound).mp cut
    have join {w j t} (pre : Delay S w j t) (tail : Delay S t n v) : Delay S w (n+j) v := by
      induction pre with
      | nil => exact tail
      | cons step _ ih => exact .cons step (ih tail)
    have le := (depth_iff (bound (scanned eq))).mpr ⟨_,join path delay⟩
    exact ⟨_,by simp [lookup,eq],Nat.le_trans (Nat.le_add_right _ _) le⟩
  · rintro ⟨_,eq,le⟩
    obtain ⟨_,h,rfl⟩ := Option.map_eq_some_iff.mp eq
    have cut := scanned h
    obtain ⟨_,delay⟩ := (depth_iff (bound cut)).mp le
    exact ⟨_,_,cut,delay⟩

/-- Physical events can change the ledger without advancing the focus. -/
theorem owner_step {f : Focus V} {t : Clock W} {h j : Installed.Host} {a : Lifetime.Event}
    (ok : Installed.observe loans h (.host a) = some j) :
    lookup P g loans k ⟨f,t,h⟩ [.io (.host a)] =
      lookup P g loans k ⟨f,t,h⟩ [] := by
  have taken : (S).act ⟨f,t,h⟩ (.io (.host a)) ⟨f,t,j⟩ :=
    ⟨by simp,by simp [advance,ok]⟩
  have same (m : Nat) (s : Focus V) :
      depth P g loans m ⟨s,t,j⟩ = depth P g loans m ⟨s,t,h⟩ := by
    induction m generalizing s with
    | zero => rfl
    | succ m ih =>
      cases s with
      | parked => rfl
      | active p => cases eq : inspect P p <;> simp [depth,advance,eq,ih]
  simp [lookup,scan,ready taken,same]

open Role Role.Recursive in
theorem role_iff {s : Spec} {code : Branch.Code} {entries : Entries} {slots : Installed.Slots}
    (ok : check s code entries = true) (schema : Installed.fits slots s.owned)
    (loans : Lifetime.Loans) (events : List (Label Sequence.Value Unit)) (n : Nat) :
    let P := program s (keys entries)
    let x := Role.Recursive.entry s (keys entries)
    profile (machine P gate loans) x events n ↔
      ∃ m, lookup P gate loans (budget s) x events = some m ∧ n ≤ m :=
  lookup_iff (evaluator_bound ok schema loans)

/-- Observe only the commands of the normalized evaluator in the budget
    experiment. Each worker uses its own certified bound. -/
def target (P : Program V) (g : Gate V W) (loans : Lifetime.Loans) (k : Nat) :
    Action (Node V W) (Label V W) :=
  fun u c v => Internal.dispatch P g loans k u c = some v

private theorem det_target : Deterministic (target P g loans k) :=
  fun _ _ _ _ a b => Option.some.inj (a.symm.trans b)

private theorem dispatch_ranked (bound : Bounded S x k) :
    Ranked S (target P g loans k) (Distance S x) k := by
  have sim := (implements bound id).1
  refine ⟨sim.bound,sim.decrease,sim.progress,?_,?_⟩
  · intro a b n e u rel moved
    obtain ⟨_,_,next,post⟩ := sim.forward (e := .inl e) rel moved
    exact ⟨_,_,(dispatch_iff id).mpr next,post⟩
  · intro a b e u rel allowed
    exact sim.backward rel ((dispatch_iff id).mp allowed)

private theorem option_ext {a b : Option Nat}
    (h : ∀ n, (∃ m, a = some m ∧ n ≤ m) ↔ (∃ m, b = some m ∧ n ≤ m)) : a = b := by
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some j => have := h j; simp at this
  | some i =>
    obtain ⟨j,rfl,le⟩ := (h i).mp ⟨_,rfl,Nat.le_refl _⟩
    obtain ⟨_,eq,ge⟩ := (h j).mpr ⟨_,rfl,Nat.le_refl _⟩
    cases eq
    exact congrArg some (Nat.le_antisymm le ge)

/-- Equality on all supplied histories characterizes contextual budget
    equivalence. The test of a single history is executable. -/
theorem same_lookup_iff {P' : Program V} {g' : Gate V W} {loans' : Lifetime.Loans}
    (left : Bounded S x k) (right : Bounded (machine P' g' loans') y n) :
    SameBudgets S x (target P g loans k) (normalize P g loans k x)
      (machine P' g' loans') y (target P' g' loans' n) (normalize P' g' loans' n y) ↔
    ∀ h, lookup P g loans k x h = lookup P' g' loans' n y h := by
  obtain ⟨_,l⟩ := (implements left id).2
  obtain ⟨_,r⟩ := (implements right id).2
  rw [same_budgets_iff (dispatch_ranked left) l det_target (dispatch_ranked right) r det_target]
  constructor
  · intro eq h
    exact option_ext fun i => (lookup_iff left).symm.trans ((eq h i).trans (lookup_iff right))
  · intro eq h i
    rw [lookup_iff left,lookup_iff right,eq]

#koto_audit cut_iff
#koto_audit lookup_iff
#koto_audit owner_step
#koto_audit role_iff
#koto_audit same_lookup_iff

end Koto.Kernel.Internal.Residual

/-! Test the actual role supplied by the independent recording. The initial
    send must agree with the player. A committed receive of true enters the
    next turn even if the I/O owner reports a completion in between. -/
namespace Koto.Role.RoundCost
open Koto.Kernel.Internal.Residual Koto.Observation.Broadcast
open Recurring RoleTrace Recursive

def pending (h : List BranchExecution.Event) :=
  lookup (program spec (keys entries)) gate loans (budget spec)
    (entry spec (keys entries)) (h.map Kernel.Label.io)

theorem pending_iff (h : List BranchExecution.Event) (n : Nat) :
    profile (Kernel.Internal.machine (program spec (keys entries)) gate loans)
      (entry spec (keys entries)) (h.map Kernel.Label.io) n ↔
      ∃ m, pending h = some m ∧ n ≤ m :=
  role_iff checked schema loans _ n

private def sent : BranchExecution.Event := .poll (.send (.bool true)) ⟨⟨1,.ok⟩,false⟩
private def reply (b : Bool) : BranchExecution.Event := .poll (.recv .bool) ⟨⟨1,.ok⟩,b⟩

theorem cases_checked :
    pending [] = some 1 ∧
    pending [sent,reply false] = some 2 ∧
    pending [sent,reply true] = some 3 ∧
    pending [.host (.admit ⟨7,1⟩),sent,reply true,.host (.result ⟨7,1⟩),
      .host (.cqe ⟨7,1⟩ false)] = some 3 ∧
    pending [sent,.poll (.recv .bool) ⟨⟨0,.wouldBlock⟩,false⟩] = some 0 ∧
    pending [reply true] = none := by decide +kernel

#koto_audit pending_iff
#koto_audit cases_checked

end Koto.Role.RoundCost
