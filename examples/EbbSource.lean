import EbbSplit

/-! Source histories carry all point replies at their original owners.
The projection includes the entire local trace before and after the cut. -/
namespace Koto.EbbSource
open EbbSplit EbbView
variable {A V R : Type} [DecidableEq A]

abbrev Call (A V R : Type) := A × Act V R

def localRun (i : A) (v : V) : List (Call A V R) → V × List R
  | [] => (v,[])
  | (j,a)::xs =>
    if j = i then
      let y := localRun i (a v).1 xs
      (y.1,(a v).2::y.2)
    else localRun i v xs

def history (u : A → V) : List (Call A V R) → (A → V) × (A → List R)
  | [] => (u,fun _ => [])
  | (j,a)::xs =>
    let c := a (u j)
    let y := history (put u j c.1) xs
    (y.1,fun i => if j = i then c.2::y.2 i else y.2 i)

theorem project (xs : List (Call A V R)) (u : A → V) (i : A) :
    localRun i (u i) xs = ((history u xs).1 i,(history u xs).2 i) := by
  induction xs generalizing u with
  | nil => rfl
  | cons c xs ih =>
    obtain ⟨j,a⟩ := c
    have h := ih (put u j (a (u j)).1)
    by_cases e : j = i
    · subst j
      rw [show put u i (a (u i)).1 i = (a (u i)).1 by simp [put]] at h
      simp only [history,localRun,ite_true,h]
    rw [show put u j (a (u j)).1 i = u i by simp [put,Ne.symm e]] at h
    simp only [history,localRun,ite_eq_right e,h]

def row (u : A → V) (before after : List (Call A V R)) (i : A) : Row V (List R) :=
  ⟨u i,fun v => localRun i v before,fun v => localRun i v after⟩

def source (f : Batch A V) (u : A → V) (before after : List (Call A V R)) (i : A) :=
  let left := history u before
  let right := history (f left.1) after
  (right.1 i,left.2 i,right.2 i)

theorem cut (f : Batch A V) (u : A → V) (before after : List (Call A V R)) (i : A) :
    settle f i (row u before after) = source f u before after i := by
  have sampled : (fun j => send (row u before after j)) = (history u before).1 := by
    funext j
    exact congrArg Prod.fst (project before u j)
  rw [settle,sampled]
  simp only [row,finish,source,project]

def doAt (i : A) (a : Act V R) (u : A → V) :=
  (put u i (a (u i)).1,(a (u i)).2)

def beforeCut (f : Batch A V) (c : Call A V R) (u : A → V) :=
  let v := doAt c.1 c.2 u
  (f v.1,v.2)

def Transparent (f : Batch A V) (c : Call A V R) :=
  ∀ u, beforeCut f c u = doAt c.1 c.2 (f u)

/-- Exact criterion for erasing a phase query for a single action.
The action need not commute with other commands on its own account. -/
theorem erase (f : Batch A V) (c : Call A V R) :
    (∃ run : (A → V) → (A → V) × R, ∀ u,
      run u = beforeCut f c u ∧ run u = doAt c.1 c.2 (f u)) ↔ Transparent f c :=
  ⟨fun ⟨_,h⟩ u => (h u).1.symm.trans (h u).2,fun h => ⟨_,fun u => ⟨rfl,h u⟩⟩⟩

theorem slide (f : Batch A V) (xs : List (Call A V R))
    (ok : ∀ c ∈ xs, Transparent f c) (u : A → V) :
    (f (history u xs).1,(history u xs).2) = history (f u) xs := by
  induction xs generalizing u with
  | nil => rfl
  | cons c xs ih =>
    obtain ⟨i,a⟩ := c
    have h := ok (i,a) (.head _) u
    have next : f (put u i (a (u i)).1) = put (f u) i (a (f u i)).1 := congrArg Prod.fst h
    have same : (a (u i)).2 = (a (f u i)).2 := by
      have eq := congrArg Prod.snd h
      exact eq
    have t := ih (fun c m => ok c (.tail _ m)) (put u i (a (u i)).1)
    rw [next] at t
    simp only [history,← t,same]

end Koto.EbbSource
