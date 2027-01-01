import HelmLive
import HelmCell

/-! A cut can change every endpoint, its private state and the wires,
including occupied ones. The demand and the observations stay logical.
The liveness certificate checks just one new bounded completion. -/
namespace Koto.HelmChange
open HelmHead HelmTrace HelmSolve HelmJoin HelmLive

variable {I O S : Type} [DecidableEq I] (mark : O → Bool)

theorem discharged (xs : List (I × O)) : due mark [] xs = [] := by
  induction xs with
  | nil => rfl
  | cons e xs ih =>
    have eq : pay mark [] e = [] := by simp [pay]
    change due mark (pay mark [] e) xs = _
    rw [eq,ih]

def goal (g : List I) : Test I O where
  met xs := due mark g xs = []
  stable q eq := (paid q).symm.trans eq
  later := by
    intro xs h ys
    change due mark g (xs ++ ys) = []
    rw [due,List.foldl_append,show xs.foldl (pay mark) g = [] from h]
    exact discharged _ _

structure Frame (I O S : Type) where
  code : Code I O S
  law : Laws code
  state : S
  need : List I

def Can (a : Frame I O S) (n : Nat) :=
  ∃ xs t, solve a.code mark n a.state a.need = some (xs,t)

theorem residual (a : Frame I O S) {n ys u} :
    Within (goal mark a.need) a.code u ys n ↔
      ∃ xs t, solve a.code mark n u (due mark a.need ys) = some (xs,t) := by
  rw [HelmSolve.exact a.law]
  constructor
  · rintro ⟨xs,t,e,h,l⟩
    change due mark a.need (ys ++ xs) = [] at h
    rw [due,List.foldl_append] at h
    exact ⟨xs,t,⟨e,h⟩,l⟩
  rintro ⟨xs,t,⟨e,h⟩,l⟩
  refine ⟨xs,t,e,?_,l⟩
  change due mark a.need (ys ++ xs) = []
  rw [due,List.foldl_append]
  exact h

/-- One finite stretch in a deployment, followed by a switch.
A recheck may choose completely different paths and private actions. -/
structure Interval (a b : Frame I O S) where
  actions : List (I × O)
  finish : S
  ran : Run a.code a.state actions finish
  balance : b.need = due mark a.need actions
  exchange : ∀ n, (∃ xs t, solve a.code mark n finish b.need = some (xs,t)) → Can mark b n

variable {mark} {a b : Frame I O S} {n : Nat}

theorem source (h : Can mark a n) : Within (goal mark a.need) a.code a.state [] n := by
  obtain ⟨xs,t,⟨e,p⟩,l⟩ := (HelmSolve.exact a.law).mp h
  exact ⟨xs,t,e,p,l⟩

theorem transfer (e : Interval mark a b)
    (h : Within (goal mark a.need) a.code e.finish e.actions n) : Can mark b n := by
  apply e.exchange
  rw [e.balance]
  exact (residual _ _).mp h

theorem keep (e : Interval mark a b) (h : Can mark a n) : Can mark b n :=
  transfer e (preserve a.law (source h) e.ran)

/-- The interval services the head found by following the owner chain
from the first unmet request, with any sufficient search depth. -/
def Served (e : Interval mark a b) :=
  ∃ i g k j x t, a.need = i::g ∧ pull a.code a.state k i = some (j,x,t) ∧ Hits j e.actions

theorem drop (e : Interval mark a b) (h : Can mark a (n+1)) (paidNow : Served e) :
    Can mark b n := by
  obtain ⟨i,g,k,j,x,t,m,p,w⟩ := paidNow
  obtain ⟨step,req⟩ := found a.law p
  obtain ⟨xs,u,c,l⟩ := (HelmSolve.exact a.law).mp h
  have needed := req _ _ c.1 (must c.2 (by simp [m]))
  obtain ⟨rs,r,q⟩ := front a.law step c.1 needed
  obtain ⟨zs,ps,v,d,_,z,y⟩ := shrink a.law step r e.ran w
  have orig : (goal mark a.need).met ([] ++ (j,x)::rs) := (paid q).symm.trans c.2
  have len := (perm q).length_eq
  simp only [List.length_cons] at len
  exact transfer e ⟨zs,v,d,lift orig z,by omega⟩

variable (stream : Nat → Frame I O S)
  (edges : ∀ k, Interval mark (stream k) (stream (k+1)))

include edges in
theorem across (i j) (l : i ≤ j) (h : Can mark (stream i) n) :
    Can mark (stream j) n := by
  induction l with
  | refl => exact h
  | step _ ih => exact keep (edges _) ih

include edges in
theorem stays (i j) (l : i ≤ j) (h : (stream i).need = []) :
    (stream j).need = [] := by
  induction l with
  | refl => exact h
  | step _ ih => rw [(edges _).balance,ih,discharged]

/-- Exact obstruction to progress, even under infinitely many
reinstallations. The test mentions a physical action in an interval,
not a change in the cost or a visible result. -/
theorem criterion (start : Can mark (stream 0) n) :
    (∃ k, (stream k).need = []) ↔
    ∀ i, (stream i).need ≠ [] → ∃ j, i ≤ j ∧ Served (edges j) := by
  constructor
  · rintro ⟨k,h⟩
    intro i pending
    have force (j) (p : (stream j).need ≠ []) (d : (stream (j+1)).need = []) :
        Served (edges j) := by
      have m := (edges j).balance.symm.trans d
      cases z : (stream j).need with
      | nil => contradiction
      | cons a g =>
        have hitHead := must m (by simp [z] : a ∈ (stream j).need)
        obtain ⟨l,x,t,u⟩ := enough (stream j).law (edges j).ran hitHead (Nat.le_refl _)
        exact ⟨a,g,_,l,x,t,z,u,(found (stream j).law u).2 _ _ (edges j).ran hitHead⟩
    have l : i ≤ k := Nat.le_of_not_gt fun a => pending (stays stream edges _ _ (Nat.le_of_lt a) h)
    induction l with
    | refl => contradiction
    | @step j ij ih =>
      by_cases z : (stream j).need = []
      · exact ih z
      exact ⟨j,ij,force _ z h⟩
  intro fair
  suffices ∀ m i, Can mark (stream i) m → ∃ k, (stream k).need = [] from this n 0 start
  intro m
  induction m with
  | zero =>
    intro i p
    obtain ⟨xs,_,e,l⟩ := (HelmSolve.exact (stream i).law).mp p
    have z : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst xs
    exact ⟨i,empty e⟩
  | succ m ih =>
    intro i p
    by_cases z : (stream i).need = []
    · exact ⟨i,z⟩
    obtain ⟨j,l,h⟩ := fair i z
    exact ih (j+1) (drop (edges j) (across stream edges i j l p) h)

end Koto.HelmChange
