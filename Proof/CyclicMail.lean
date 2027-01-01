import Proof.DecisionMail

/-! A single withheld owner suffices to characterize safety even with
feedback. Publication is final. Delivery may be delayed and duplicated. -/
namespace Koto.CyclicMail
open Vane (Set Edge)
open DecisionMail
variable {E : Type} {d : Edge E} {r s : Rule E} {b : Set E} {l m : Mail E}
  {i k : E} {f : Spec E}

/-- The observer withholds k and records which owners can still publish. -/
abbrev Views (E : Type) := Set E → Edge E

def possible (d : Edge E) (r : Rule E) : Views E :=
  fun b k j => ∃ l, Run d r b l ∧ ¬Done l k ∧ Done l j

def Inside (p : Set E) (m : Mail E) := ∀ a ∈ m, p a.1

/-- Test every matching input and every omitted owner independently.
No test reads the actual private vector at execution. -/
def allow (f : Spec E) (v : Views E) : Rule E :=
  fun i x m y => ∀ b, (b i ↔ x) → Matches (f b) m →
    ∀ k, Inside (v b k) m →
      (i = k → (f b i ↔ y)) ∧ (i ≠ k → v b k i)

def Checks (f : Spec E) (d : Edge E) (r : Rule E) (v : Views E) :=
  ∀ i x m y, Routed d i m → r i x m y → allow f v i x m y

variable {v : Views E}

theorem invariant (check : Checks f d r v) (run : Run d r b l) :
    Matches (f b) l ∧ ∀ k, ¬Done l k → Inside (v b k) l := by
  induction run with
  | start => simp [Matches,Inside]
  | @send l m i y _ fresh wire sub act ih =>
    have test := check _ _ _ _ wire act b Iff.rfl (fun a u => ih.1 a (sub u))
    constructor
    · intro a t
      rcases List.mem_cons.mp t with rfl|h
      · exact (test i (fun a u => ih.2 i fresh _ (sub u))).1 rfl
      exact ih.1 a h
    intro k absent a t
    have old : ¬Done l k := fun ⟨q,p⟩ => absent ⟨q,List.mem_cons_of_mem _ p⟩
    rcases List.mem_cons.mp t with rfl|h
    · exact (test k (fun a u => ih.2 k old _ (sub u))).2
        (fun e => absent ⟨y, e ▸ List.mem_cons_self⟩)
    exact ih.2 k old a h

theorem sound (check : Checks f d r v) : Correct f d r :=
  fun _ _ a => (invariant check a).1

/-- Replay a second run over a first, skipping already published answers.
No new sender is introduced. No completeness assumption is used. -/
theorem merge (ok : Correct f d r) (h : Run d r b l) (g : Run d r b m) :
    ∃ u, Run d r b u ∧ l ⊆ u ∧ m ⊆ u ∧ u ⊆ l ++ m := by
  induction g with
  | start => exact ⟨_,h,List.Subset.refl _,by simp,by simp⟩
  | @send t w j y z fresh wire sub act ih =>
    obtain ⟨u,run,left,right,only⟩ := ih
    have inc : u ⊆ l ++ (j,y)::t := by
      intro a mem
      exact List.mem_append.mpr ((List.mem_append.mp (only mem)).imp_right
        (List.mem_cons_of_mem _))
    by_cases done : Done u j
    · obtain ⟨p,q⟩ := done
      have same : p = y := propext ((ok b u run _ q).symm.trans
        (ok b _ (.send z fresh wire sub act) _ List.mem_cons_self))
      exact ⟨u,run,left,List.cons_subset.mpr ⟨same ▸ q,right⟩,inc⟩
    exact ⟨_,.send run done wire (fun _ a => right (sub a)) act,
      fun _ a => List.mem_cons_of_mem _ (left a), List.cons_subset_cons _ right,
      List.cons_subset.mpr ⟨List.mem_append_right _ List.mem_cons_self,inc⟩⟩

/-- Individual possibilities combine for every finite observation.
The whole row need not itself be realizable in a finite run. -/
theorem assemble (ok : Correct f d r) (matchF : Matches (f b) m)
    (seen : Inside (possible d r b k) m) :
    ∃ u, Run d r b u ∧ ¬Done u k ∧ m ⊆ u := by
  induction m with
  | nil => exact ⟨[],.start,by simp [Done],by simp⟩
  | cons a t ih =>
    obtain ⟨l,h,missing,tail⟩ := ih (fun a z => matchF a (List.mem_cons_of_mem _ z))
      (fun a z => seen a (List.mem_cons_of_mem _ z))
    obtain ⟨w,g,other,y,done⟩ := seen a List.mem_cons_self
    obtain ⟨u,run,p,q,only⟩ := merge ok h g
    have eq : y = a.2 := propext ((ok b _ g _ done).symm.trans (matchF _ List.mem_cons_self))
    refine ⟨u,run,?_,List.cons_subset.mpr ⟨q (show (a.1,a.2) ∈ w from eq ▸ done),fun _ x => p (tail x)⟩⟩
    rintro ⟨v,t⟩
    exact (List.mem_append.mp (only t)).elim (fun y => missing ⟨v,y⟩) (fun y => other ⟨v,y⟩)

theorem principal (ok : Correct f d r) : Checks f d r (possible d r) := by
  intro i x m y wire act b eq truth k seen
  obtain ⟨u,run,absent,sub⟩ := assemble ok truth seen
  have go := fun (fresh : ¬Done u i) =>
    Run.send run fresh wire sub (i := i) (y := y)
      (show r i (b i) m y from (propext eq).symm ▸ act)
  constructor
  · rintro rfl
    exact ok b _ (go absent) _ List.mem_cons_self
  intro ne
  by_cases done : Done u i
  · exact ⟨u,run,absent,done⟩
  refine ⟨_,go done,?_,_,List.mem_cons_self⟩
  rintro ⟨z,t⟩
  exact (List.mem_cons.mp t).elim (fun e => ne (congrArg Prod.fst e.symm))
    (fun a => absent ⟨z,a⟩)

theorem least (check : Checks f d r v) (a : possible d r b k i) : v b k i := by
  obtain ⟨_,run,absent,_,mem⟩ := a
  exact (invariant check run).2 _ absent _ mem

theorem safety : Correct f d r ↔ ∃ v, Checks f d r v :=
  ⟨fun a => ⟨_,principal a⟩,fun ⟨_,a⟩ => sound a⟩

/-- Each step chooses an implementation and uses its own permitted wires.
In particular the union of the topologies cannot be used by one action. -/
def mix {A : Type} (wire : A → Edge E) (rule : A → Rule E) : Rule E :=
  fun i x m y => ∃ a, Routed (wire a) i m ∧ rule a i x m y

theorem switching {A : Type} (wire : A → Edge E) (rule : A → Rule E) :
    Correct f (fun _ _ => True) (mix wire rule) ↔
      ∃ v, ∀ a, Checks f (wire a) (rule a) v := by
  constructor
  · intro ok
    refine ⟨_,fun a i x m y w t =>
      principal ok i x m y (fun _ _ => trivial) ⟨a,w,t⟩⟩
  rintro ⟨v,h⟩
  apply sound (v := v)
  rintro i x m y _ ⟨a,w,t⟩
  exact h a i x m y w t

/-- A nonempty pending set has an action supported from outside it.
Quantifying over arbitrary sets excludes infinite regress as well as cycles. -/
def Escape (f : Spec E) (d : Edge E) (r : Rule E) :=
  ∀ b (pending : Set E), (∃ i, pending i) →
    ∃ i m, pending i ∧ Routed d i m ∧ Matches (f b) m ∧
      Inside (fun j => ¬pending j) m ∧ r i (b i) m (f b i)

theorem first (ok : Correct f d r) (live : Complete d r) : Escape f d r := by
  rintro b p ⟨i,u⟩
  obtain ⟨l,h,all⟩ := live b [i]
  have someDone : ∃ a ∈ l, p a.1 := by
    obtain ⟨_,t⟩ := all i List.mem_cons_self
    exact ⟨_,t,u⟩
  clear all
  induction h with
  | start => simp at someDone
  | @send l m j y h fresh wire sub act ih =>
    by_cases someOld : ∃ a ∈ l, p a.1
    · exact ih someOld
    obtain ⟨a,t,z⟩ := someDone
    rcases List.mem_cons.mp t with rfl|w
    · have eq := propext (ok b _ (.send h fresh wire sub act) _ List.mem_cons_self)
      exact ⟨j,m,z,wire,fun a v => ok b _ h a (sub v),
        fun a v mem => someOld ⟨a,sub v,mem⟩,eq.symm ▸ act⟩
    exact (someOld ⟨_,w,z⟩).elim

theorem finish (ok : Correct f d r) (free : Escape f d r) (b : Set E) (j : E) :
    CanFinish d r b j := by
  apply Classical.byContradiction
  intro h
  obtain ⟨i,m,stuck,wire,a,prior,act⟩ := free b (fun i => ¬CanFinish d r b i) ⟨j,h⟩
  apply stuck
  intro l run
  have each : ∀ k ∈ m.map Prod.fst, CanFinish d r b k := by
    intro k t
    obtain ⟨u,v,rfl⟩ := List.mem_map.mp t
    exact Classical.byContradiction (prior u v)
  obtain ⟨z,g,all⟩ := together run _ each
  by_cases done : Done (z ++ l) i
  · exact ⟨z,g,done⟩
  exact ⟨(i,f b i)::z,.send g done wire (supplied (ok b _ g) a all) act,
    _,List.mem_cons_self⟩

theorem extension (ok : Correct f d r) (free : Escape f d r) (run : Run d r b l)
    (xs : List E) : ∃ z, Run d r b (z ++ l) ∧ ∀ i ∈ xs, Done (z ++ l) i :=
  together run xs (fun i _ => finish ok free b i)

theorem complete_iff (ok : Correct f d r) : Complete d r ↔ Escape f d r := by
  refine ⟨first ok,fun free b xs => ?_⟩
  obtain ⟨_,h,t⟩ := extension ok free (.start (b := b)) xs
  exact ⟨_,h,t⟩

theorem realizes (free : Escape f d (allow f v)) :
    Correct f d (allow f v) ∧ Complete d (allow f v) := by
  have ok := sound (f := f) (d := d) (v := v) (r := allow f v) (fun _ _ _ _ _ a => a)
  exact ⟨ok,(complete_iff ok).mpr free⟩

/-- The right side does not quantify over programs, traces, schedules
or histories. Different inputs may require opposite directions. -/
theorem synthesis :
    (∃ r, Correct f d r ∧ Complete d r) ↔ ∃ v, Escape f d (allow f v) := by
  constructor
  · rintro ⟨r,ok,live⟩
    refine ⟨possible d r,fun b p h => ?_⟩
    obtain ⟨i,m,w,route,t,u,act⟩ := first ok live b p h
    exact ⟨i,m,w,route,t,u,principal ok _ _ _ _ route act⟩
  rintro ⟨v,a⟩
  exact ⟨_,realizes a⟩

/-- The action test is insensitive to inbox order and multiplicity.
It remains enabled as more honest evidence accumulates. -/
theorem monotone {x y : Prop} (h : m ⊆ l) (a : allow f v i x m y) :
    allow f v i x l y :=
  fun b eq t k p => a b eq (fun x z => t x (h z)) k (fun x z => p x (h z))

theorem enlarge (check : Checks f d r v) (run : Run d r b l) :
    Run d (allow f v) b l := by
  induction run with
  | start => exact .start
  | send _ fresh wire sub act ih => exact .send ih fresh wire sub (check _ _ _ _ wire act)

/-- Maximize all safe actions for the inferred rows at once. The rows
remain exact even for a partial program that never completes. -/
theorem saturation (ok : Correct f d r) :
    possible d (allow f (possible d r)) = possible d r := by
  funext b k i
  apply propext
  refine ⟨least (f := f) (v := possible d r) (fun _ _ _ _ _ a => a),?_⟩
  rintro ⟨w,h,t,u⟩
  exact ⟨w,enlarge (principal ok) h,t,u⟩

private theorem readyAt (ok : Correct f d r) (logs : Nat → Mail E)
    (runs : ∀ t, Run d r b (logs t)) (grows : ∀ t u, t ≤ u → logs t ⊆ logs u)
    (t : Matches (f b) m) (prior : Inside (fun i => ¬¬∃ n, Done (logs n) i) m) :
    ∃ n, ∀ u, n ≤ u → m ⊆ logs u := by
  have all : ∀ w : Mail E, w ⊆ m → ∃ n, ∀ u, n ≤ u → w ⊆ logs u := by
    intro w
    induction w with
    | nil => exact fun _ => ⟨0,fun _ _ => by simp⟩
    | cons a w ih =>
      intro sub
      obtain ⟨mem,tail⟩ := List.cons_subset.mp sub
      obtain ⟨n,y,p⟩ := Classical.byContradiction (prior a mem)
      obtain ⟨k,next⟩ := ih tail
      have eq : y = a.2 := propext ((ok b _ (runs n) _ p).symm.trans (t _ mem))
      exact ⟨max n k,fun u le => List.cons_subset.mpr
        ⟨grows n u (Nat.le_trans (Nat.le_max_left _ _) le)
          (show (a.1,a.2) ∈ logs n from eq ▸ p),
         next u (Nat.le_trans (Nat.le_max_right _ _) le)⟩⟩
  exact all m (List.Subset.refl _)

theorem eventual (ok : Correct f d r) (free : Escape f d r)
    (logs : Nat → Mail E) (runs : ∀ t, Run d r b (logs t))
    (grows : ∀ t u, t ≤ u → logs t ⊆ logs u)
    (service : Served d r b logs) (j : E) : ∃ n, Done (logs n) j := by
  apply Classical.byContradiction
  intro h
  obtain ⟨i,m,never,wire,t,prior,act⟩ := free b (fun i => ¬∃ n, Done (logs n) i) ⟨j,h⟩
  apply never
  apply service _ _ _ wire act
  exact readyAt ok logs runs grows t prior

section Replacement
variable {A : Type} {wire : A → Edge E} {rule : A → Rule E}

/-- Each owner independently picks one version. -/
def install (wire : A → Edge E) (rule : A → Rule E) (pick : E → A) : Rule E :=
  fun i x m y => Routed (wire (pick i)) i m ∧ rule (pick i) i x m y

def Supports (f : Spec E) (d : Edge E) (r : Rule E) (b p : Set E) (i : E) :=
  ∃ m, Routed d i m ∧ Matches (f b) m ∧ Inside (fun j => ¬p j) m ∧
    r i (b i) m (f b i)

def Robust (f : Spec E) (wire : A → Edge E) (rule : A → Rule E) :=
  ∀ b (p : Set E), (∃ i, p i) → ∃ i, p i ∧ ∀ a, Supports f (wire a) (rule a) b p i

theorem installed (checks : ∀ a, Checks f (wire a) (rule a) v) (pick : E → A) :
    Correct f (fun _ _ => True) (install wire rule pick) :=
  sound (v := v) (fun i x m y _ t => checks (pick i) i x m y t.1 t.2)

/-- A universal quantifier over deployments becomes one choice of a
pending owner that can answer under every version, for each pending set. -/
theorem deployments (checks : ∀ a, Checks f (wire a) (rule a) v) (default : A) :
    (∀ pick, Complete (fun _ _ => True) (install wire rule pick)) ↔
      Robust f wire rule := by
  constructor
  · intro all b p pending
    apply Classical.byContradiction
    intro bad
    have no : ∀ i, ∃ a, p i → ¬Supports f (wire a) (rule a) b p i := by
      intro i
      by_cases w : p i
      · have ex : ∃ a, ¬Supports f (wire a) (rule a) b p i := by
          apply Classical.byContradiction
          exact fun h => bad ⟨i,w,fun a => Classical.byContradiction (fun u => h ⟨a,u⟩)⟩
        obtain ⟨a,t⟩ := ex
        exact ⟨a,fun _ => t⟩
      exact ⟨default,fun h => (w h).elim⟩
    obtain ⟨pick,block⟩ := Classical.axiomOfChoice no
    obtain ⟨i,m,w,_,t,u,h,z⟩ := first (installed checks pick) (all pick) b p pending
    exact block i w ⟨m,h,t,u,z⟩
  intro robust pick
  apply (complete_iff (installed checks pick)).mpr
  intro b p pending
  obtain ⟨i,w,all⟩ := robust b p pending
  obtain ⟨m,h,t,u,z⟩ := all (pick i)
  exact ⟨i,m,w,fun _ _ => trivial,t,u,h,z⟩

/-- Weak service across replacement. If from some point on every version
can act (possibly on different inboxes), the owner eventually publishes. -/
def Responsive (wire : A → Edge E) (rule : A → Rule E) (b : Set E)
    (logs : Nat → Mail E) :=
  ∀ i, (∃ n, ∀ t, n ≤ t → ∀ a, ∃ m y, Routed (wire a) i m ∧ m ⊆ logs t ∧
    rule a i (b i) m y) → ∃ n, Done (logs n) i

theorem live (checks : ∀ a, Checks f (wire a) (rule a) v) (robust : Robust f wire rule)
    (versions : List A) (cover : ∀ a, a ∈ versions) (logs : Nat → Mail E)
    (runs : ∀ t, Run (fun _ _ => True) (mix wire rule) b (logs t))
    (grows : ∀ t u, t ≤ u → logs t ⊆ logs u)
    (service : Responsive wire rule b logs) (j : E) : ∃ n, Done (logs n) j := by
  apply Classical.byContradiction
  intro h
  have ok := (switching (f := f) wire rule).mpr ⟨v,checks⟩
  obtain ⟨i,never,all⟩ := robust b (fun i => ¬∃ n, Done (logs n) i) ⟨j,h⟩
  apply never
  apply service
  have each : ∀ a, ∃ n, ∀ t, n ≤ t → ∃ m y, Routed (wire a) i m ∧ m ⊆ logs t ∧
      rule a i (b i) m y := by
    intro a
    obtain ⟨m,w,t,p,act⟩ := all a
    obtain ⟨n,q⟩ := readyAt ok logs runs grows t p
    exact ⟨n,fun u le => ⟨m,_,w,q u le,act⟩⟩
  have many : ∀ as : List A, ∃ n, ∀ t, n ≤ t → ∀ a ∈ as, ∃ m y,
      Routed (wire a) i m ∧ m ⊆ logs t ∧ rule a i (b i) m y := by
    intro as
    induction as with
    | nil => exact ⟨0,by simp⟩
    | cons a as ih =>
      obtain ⟨n,p⟩ := each a
      obtain ⟨k,q⟩ := ih
      refine ⟨max n k,fun t le u z => ?_⟩
      rcases List.mem_cons.mp z with rfl|mem
      · exact p t (Nat.le_trans (Nat.le_max_left _ _) le)
      exact q t (Nat.le_trans (Nat.le_max_right _ _) le) _ mem
  obtain ⟨n,p⟩ := many versions
  exact ⟨n,fun t le a => p t le _ (cover a)⟩

end Replacement
end Koto.CyclicMail
