import Proof.LeastCut

/-! Lower progress tests without distributing choices over conjunctions. -/
namespace Koto.Link.Buffered.RoleFormula
open Koto.Lifetime.Causal (Below)
open RoleGuard (Point pos)
open Resize.Reports (sparse)
open RolePublishers (At)
variable {n : Nat}

inductive Test (n : Nat) where
  | const (value : Bool)
  | ge (i : Fin n) (k : Nat)
  | both (left right : Test n)
  | either (left right : Test n)
  deriving DecidableEq

def eval (x : Point n) : Test n → Bool
  | .const b => b
  | .ge i k => decide (k ≤ x i)
  | .both l r => eval x l && eval x r
  | .either l r => eval x l || eval x r

def anyOf : Test n → Test n → Test n
  | .const b, r => if b then .const true else r
  | l, .const b => if b then .const true else l
  | l, r => if l = r then l else .either l r

theorem eval_any (x : Point n) (a b : Test n) :
    eval x (anyOf a b) = (eval x a || eval x b) := by
  unfold anyOf
  split <;> split <;> simp_all [eval]

/-- Keep a common continuation once. This also absorbs a branch
whose success is already necessary on the other side. -/
private def factor (a b : Test n) : Test n :=
  match a, b with
  | .either l u, .either r v =>
    if u = b then b else if v = a then a
    else if u = v then .either (.both l r) u else .both a b
  | .either _ u, r => if u = r then r else .both a b
  | l, .either _ v => if v = l then l else .both a b
  | _, _ => Test.both a b

private theorem eval_factor (x : Point n) (a b : Test n) :
    eval x (factor a b) = (eval x a && eval x b) := by
  unfold factor
  split <;> (repeat' split)
  all_goals subst_vars; simp only [eval] <;> grind

def allOf : Test n → Test n → Test n
  | .const b, r => if b then r else .const false
  | l, .const b => if b then l else .const false
  | l, r => if l = r then l else factor l r

theorem eval_all (x : Point n) (a b : Test n) :
    eval x (allOf a b) = (eval x a && eval x b) := by
  unfold allOf
  split <;> split <;> simp_all [eval,eval_factor]

def alternatives (ts : List (Test n)) := ts.foldr anyOf (.const false)
def obligations (ts : List (Test n)) := ts.foldr allOf (.const true)

theorem eval_alternatives (x : Point n) (ts : List (Test n)) :
    eval x (alternatives ts) = true ↔ ∃ t ∈ ts, eval x t = true := by
  unfold alternatives
  induction ts with
  | nil => simp [eval]
  | cons t ts ih => simp [eval_any,ih]

theorem eval_obligations (x : Point n) (ts : List (Test n)) :
    eval x (obligations ts) = true ↔ ∀ t ∈ ts, eval x t = true := by
  unfold obligations
  induction ts with
  | nil => simp [eval]
  | cons t ts ih => simp [eval_all,ih]

theorem stable (t : Test n) {x y : Point n} (le : Below x y) :
    eval x t = true → eval y t = true := by
  induction t with
  | const => exact id
  | ge i k =>
    simp only [eval,decide_eq_true_eq]
    exact fun bound => Nat.le_trans bound (le i)
  | both l r a b => simp only [eval,Bool.and_eq_true]; exact fun h => ⟨a h.1,b h.2⟩
  | either l r a b => simp only [eval,Bool.or_eq_true]; exact Or.imp a b

/-- A witness run for each queried commitment. Only the thresholds
present in the residual comparison need evidence. -/
abbrev Evidence (n : Nat) := Fin n → Nat → List Turn

def withoutEvent (hi : Point n) (i : Fin n) (k : Nat) : Point n :=
  fun j => if i = j then min (hi j) (k-1) else hi j

def check (cap : Capacity) (s : Room n) (hi : Point n) (runs : Evidence n) : Test n → Bool
  | .const _ => true
  | .ge _ 0 => true
  | .ge i (k+1) => RoleGuard.full cap s (withoutEvent hi i (k+1)) (runs i (k+1))
  | .both a b | .either a b => check cap s hi runs a && check cap s hi runs b

/-- Progress past the greatest cut omitting a send forces that send.
The hold itself can already force it. -/
def force (lo hi row : Point n) : Test n :=
  if (List.finRange n).all (fun i => decide (lo i ≤ row i)) then
    alternatives ((sparse hi row).map fun (i,k) => .ge i k)
  else .const true

def compile (lo hi : Point n) (runs : Evidence n) : Test n → Test n
  | .const b => .const b
  | .ge _ 0 => .const true
  | .ge i (k+1) => force lo hi (pos (runs i (k+1)))
  | .both a b => allOf (compile lo hi runs a) (compile lo hi runs b)
  | .either a b => anyOf (compile lo hi runs a) (compile lo hi runs b)

private theorem force_iff {lo hi row x : Point n} (credible : Below x hi) :
    eval x (force lo hi row) = true ↔ ¬ Below (fun i => max (lo i) (x i)) row := by
  unfold force
  simp only [List.all_eq_true, List.mem_finRange, forall_const,decide_eq_true_eq]
  split
  next h =>
    have key := Resize.Reports.permits_sparse [row] credible
    simp only [Resize.Reports.permits,List.map_cons,List.map_nil,List.all_cons,List.all_nil,
      Bool.and_true,List.any_eq_true,Prod.exists,decide_eq_true_eq,
      Resize.Reports.Passes,List.mem_singleton,forall_eq] at key
    rw [eval_alternatives]
    refine Iff.trans ?_ (key.trans ?_)
    · constructor
      · rintro ⟨t,mem,hit⟩
        obtain ⟨⟨i,k⟩,present,rfl⟩ := List.mem_map.mp mem
        exact ⟨i,k,present,of_decide_eq_true hit⟩
      · rintro ⟨i,k,mem,le⟩
        exact ⟨.ge i k,List.mem_map.mpr ⟨(i,k),mem,rfl⟩,decide_eq_true le⟩
    exact not_congr ⟨fun le i => Nat.max_le.mpr ⟨h i,le i⟩,
      fun le i => Nat.le_trans (Nat.le_max_right _ _) (le i)⟩
  next h =>
    exact iff_of_true rfl (fun high => h fun i => Nat.le_trans (Nat.le_max_left _ _) (high i))

variable {cap : Capacity} {s f : Room n} {lo hi x : Point n} {ref : List Turn}

/-- One family of capped executions works for every comparison at the
same ceiling. Its existence is independent of the search implementation. -/
theorem witnesses (reference : Run cap s ref f) (stop : Stopped cap f) (hi : Point n) :
    ∃ runs, ∀ t, check cap s hi runs t = true := by
  let full := fun i k => RoleGuard.full_exists reference stop (withoutEvent hi i k)
  refine ⟨fun i k => (full i k).choose,?_⟩
  intro t
  induction t with
  | const => rfl
  | ge i k =>
    cases k with
    | zero => rfl
    | succ k => exact (full i (k+1)).choose_spec
  | both _ _ l r | either _ _ l r => exact Bool.and_eq_true_iff.mpr ⟨l,r⟩

/-- The least compatible cut makes disjunction exact. Every occurrence
of a leaf is compiled independently, even under nested choices. -/
theorem at_least {runs : Evidence n} {m : Point n} (credible : Below x hi)
    (hit : At cap s (fun i => max (lo i) (x i)) hi m)
    (least : ∀ y, At cap s (fun i => max (lo i) (x i)) hi y → Below m y)
    (t : Test n) (ok : check cap s hi runs t = true) :
    eval x (compile lo hi runs t) = eval m t := by
  induction t with
  | const => rfl
  | both a b l r | either a b l r =>
    obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp ok
    simp [compile,eval_all,eval_any,l left,r right,eval]
  | ge i k =>
    cases k with
    | zero => simp [compile,eval]
    | succ k =>
      have valid : RoleGuard.full cap s (withoutEvent hi i (k+1)) (runs i (k+1)) = true := ok
      obtain ⟨run,bound,top⟩ := RoleGuard.greatest valid
      apply Bool.eq_iff_iff.mpr
      rw [compile,force_iff credible,eval,decide_eq_true_eq]
      constructor
      · intro excluded
        obtain ⟨w,u,path,rfl,floor,ceiling⟩ := hit
        apply Nat.le_of_not_gt
        intro lt
        have under : Below (pos w) (withoutEvent hi i (k+1)) := by
          intro j
          unfold withoutEvent
          split
          · next h => subst j; exact Nat.le_min.mpr ⟨ceiling i,by omega⟩
          · exact ceiling j
        exact excluded (fun j => Nat.le_trans (floor j) (top path under j))
      · intro met low
        have upper : Below (pos (runs i (k+1))) hi := by
          intro j
          apply Nat.le_trans (bound j)
          unfold withoutEvent
          split <;> omega
        have le := least _ ⟨_,_,run,rfl,low,upper⟩ i
        have short := bound i
        simp only [withoutEvent,ite_true] at short
        omega

theorem exact (reference : Run cap s ref f) (stop : Stopped cap f) (fit : Fits cap s.queues)
    (credible : Below x hi) (possible : ∃ y, At cap s (fun i => max (lo i) (x i)) hi y)
    {runs : Evidence n} {t : Test n} (ok : check cap s hi runs t = true) :
    eval x (compile lo hi runs t) = true ↔
      ∀ y, At cap s (fun i => max (lo i) (x i)) hi y → eval y t = true := by
  obtain ⟨m,hit,low⟩ := LeastCut.least reference stop fit possible
  rw [at_least credible hit low t ok]
  exact ⟨fun h y path => stable t (low y path) h,fun ok' => ok' _ hit⟩

end Koto.Link.Buffered.RoleFormula
