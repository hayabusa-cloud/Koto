import Proof.Decomposition
import Proof.HandlerRecognizer

/-! Finite synthesis checks the greatest ranked simulation for each
    tuple of deterministic local tables. The search bounds storage and
    silent work. It never truncates the observed history. -/
namespace Koto.Observation.Search
open Koto.OpenHandler.Discard.Recursive (Domain)

variable {X Y E : Type}

structure Graph (X E : Type) where
  states : Domain X
  events : Domain E
  silent : X → X → Bool
  act : X → E → X → Bool

def Graph.source (g : Graph X E) : Machine X E :=
  ⟨fun x u => g.silent x u,fun x e u => g.act x e u⟩

abbrev Table (Y E : Type) := Y → E → Y → Bool

def behavior (t : Table Y E) : Action Y E := fun y e v => t y e v

abbrev Pair (X Y : Type) := X × Y × Nat

def relates (ps : List (Pair X Y)) (x : X) (y : Y) (n : Nat) := (x,y,n) ∈ ps

private def keep (g : Graph X E) (d : Domain Y) (t : Table Y E) (k : Nat)
    (ps : List (Pair X Y)) (p : Pair X Y) : Bool :=
  letI := g.states.equal
  letI := d.equal
  let (x,y,n) := p
  decide (n ≤ k ∧
    (∀ u ∈ g.states.enumerate (), g.silent x u = true →
      ∃ r ∈ ps, r.1 = u ∧ r.2.1 = y ∧ r.2.2 < n) ∧
    (0 < n → ∃ u ∈ g.states.enumerate (), g.silent x u = true) ∧
    (∀ e ∈ g.events.enumerate (), ∀ u ∈ g.states.enumerate (), g.act x e u = true →
      ∃ r ∈ ps, r.1 = u ∧ t y e r.2.1 = true) ∧
    (n = 0 → ∀ e ∈ g.events.enumerate (), ∀ v ∈ d.enumerate (), t y e v = true →
      ∃ r ∈ ps, r.2.1 = v ∧ g.act x e r.1 = true))

variable {g : Graph X E} {t : Table Y E} {k : Nat} {d : Domain Y}
  {ps : List (Pair X Y)} {R : X → Y → Nat → Prop}

private theorem preserve (sim : Ranked g.source (behavior t) R k)
    (sub : ∀ {x y n}, R x y n → relates ps x y n) (x y n) (ok : R x y n) :
    relates (ps.filter (keep g d t k ps)) x y n := by
  apply List.mem_filter.mpr
  refine ⟨sub ok,?_⟩
  simp only [keep,decide_eq_true_eq]
  refine ⟨sim.bound ok,?_,?_,?_,?_⟩
  · intro u _ step
    obtain ⟨m,lt,next⟩ := sim.decrease ok step
    exact ⟨_,sub next,rfl,rfl,lt⟩
  · intro pos
    cases n with
    | zero => contradiction
    | succ =>
      obtain ⟨u,step⟩ := sim.progress ok
      exact ⟨u,g.states.mem u,step⟩
  · intro e _ u _ step
    obtain ⟨v,m,move,next⟩ := sim.forward (e := e) ok step
    exact ⟨_,sub next,rfl,move⟩
  · rintro rfl e _ v _ move
    obtain ⟨u,m,step,next⟩ := sim.backward (e := e) ok move
    exact ⟨_,sub next,rfl,step⟩

private theorem ranked (fixed : ps.filter (keep g d t k ps) = ps) :
    Ranked g.source (behavior t) (relates ps) k := by
  have fact (x y n) (rel : relates ps x y n) := List.filter_eq_self.mp fixed (x,y,n) rel
  simp only [keep,decide_eq_true_eq] at fact
  constructor
  · exact fun {_ _ _} h => (fact _ _ _ h).1
  · intro x y n u rel step
    obtain ⟨⟨a,b,m⟩,mem,ha,hb,lt⟩ := (fact x y n rel).2.1 u (g.states.mem u) step
    change a = u at ha
    change b = y at hb
    subst a b
    exact ⟨m,lt,mem⟩
  · intro x y n rel
    obtain ⟨u,_,step⟩ := (fact _ _ _ rel).2.2.1 (Nat.succ_pos _)
    exact ⟨u,step⟩
  · intro x y n e u rel step
    obtain ⟨⟨a,v,m⟩,mem,ha,move⟩ :=
      (fact x y n rel).2.2.2.1 e (g.events.mem e) u (g.states.mem u) step
    change a = u at ha
    subst a
    exact ⟨v,m,move,mem⟩
  · intro x y e v rel move
    obtain ⟨⟨u,b,m⟩,mem,hb,step⟩ :=
      (fact x y 0 rel).2.2.2.2 rfl e (g.events.mem e) v (d.mem v) move
    change b = v at hb
    subst b
    exact ⟨u,m,step,mem⟩

private def prune (test : List X → X → Bool) (xs : List X) : List X :=
  let ys := xs.filter (test xs)
  if _lt : ys.length < xs.length then prune test ys else xs
termination_by xs.length
decreasing_by assumption

private theorem stable (test : List X → X → Bool) (xs : List X) :
    let ys := prune test xs
    ys.filter (test ys) = ys := by
  rw [prune]
  dsimp only
  split
  · exact stable test _
  · exact List.filter_sublist.eq_of_length
      (Nat.le_antisymm List.filter_sublist.length_le (Nat.le_of_not_gt (by assumption)))
termination_by xs.length
decreasing_by assumption

private theorem retain (sim : Ranked g.source (behavior t) R k) (ps : List (Pair X Y))
    (sub : ∀ {x y n}, R x y n → relates ps x y n) :
    ∀ {x y n}, R x y n → relates (prune (keep g d t k) ps) x y n := by
  rw [prune]
  split
  · exact retain sim _ (fun h => preserve sim sub _ _ _ h)
  · exact sub
termination_by ps.length
decreasing_by assumption

def solve (g : Graph X E) (d : Domain Y) (t : Table Y E) (k : Nat) :=
  prune (keep g d t k) ((g.states.enumerate ()).flatMap fun x =>
    (d.enumerate ()).flatMap fun y => (List.range (k+1)).map fun n => (x,y,n))

theorem sound (g : Graph X E) (d : Domain Y) (t : Table Y E) (k : Nat) :
    Ranked g.source (behavior t) (relates (solve g d t k)) k :=
  ranked (stable _ _)

theorem greatest (sim : Ranked g.source (behavior t) R k) (h : R x y n) :
    relates (solve g d t k) x y n := by
  apply retain sim _ _ h
  intro u v i r
  exact List.mem_flatMap.mpr ⟨u,g.states.mem u,List.mem_flatMap.mpr ⟨v,d.mem v,
    List.mem_map.mpr ⟨i,List.mem_range.mpr (Nat.lt_succ_of_le (sim.bound r)),rfl⟩⟩⟩

namespace Enumerate

def optional (d : Domain Y) : Domain (Option Y) where
  seed := none
  enumerate _ := none :: (d.enumerate ()).map some
  mem := by
    intro a
    cases a with
    | none => exact .head _
    | some b => exact .tail _ (List.mem_map.mpr ⟨b,d.mem b,rfl⟩)
  equal := by letI := d.equal; infer_instance

variable {I : Type} {B : I → Type}

private def rows [DecidableEq I] (b : ∀ i, Domain (B i)) : List I → List (∀ i, B i)
  | [] => [fun i => (b i).seed]
  | i :: is => (rows b is).flatMap fun rest =>
      ((b i).enumerate ()).map fun v j => if eq : i = j then eq ▸ v else rest j

private theorem cover [DecidableEq I] (b : ∀ i, Domain (B i)) (is : List I) (f : ∀ i, B i) :
    ∃ g ∈ rows b is, ∀ i ∈ is, g i = f i := by
  induction is with
  | nil => exact ⟨_,.head _,by simp⟩
  | cons i is ih =>
    obtain ⟨g,hg,same⟩ := ih
    refine ⟨_,List.mem_flatMap.mpr ⟨g,hg,List.mem_map.mpr ⟨f i,(b i).mem _,rfl⟩⟩,?_⟩
    intro j hj
    by_cases eq : i = j
    · subst j; simp
    · simp [eq,same j ((List.mem_cons.mp hj).resolve_left (Ne.symm eq))]

def family (sites : Domain I) (b : ∀ i, Domain (B i)) : Domain (∀ i, B i) := by
  letI := sites.equal
  letI : ∀ i, DecidableEq (B i) := fun i => (b i).equal
  refine ⟨fun i => (b i).seed,fun _ => rows b (sites.enumerate ()),?_,?_⟩
  · intro f
    obtain ⟨g,hg,agree⟩ := cover b (sites.enumerate ()) f
    exact (funext (fun i => agree i (sites.mem i))) ▸ hg
  · intro f g
    if h : ∀ i ∈ sites.enumerate (), f i = g i then
      exact isTrue (funext fun i => h i (sites.mem i))
    else
      exact isFalse (fun eq => h (fun i _ => congrFun eq i))

/-! Traverse a product without building the list of assignments. The
    first coordinate varies fastest, as in the reference enumeration. -/
variable {W : Type}

private theorem find_flatMap {xs : List X} {f : X → List Y} {test : Y → Option W} :
    (xs.flatMap f).findSome? test = xs.findSome? (fun x => (f x).findSome? test) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons,List.findSome?_append,ih,List.findSome?_cons]
    cases (f x).findSome? test <;> rfl

private def visit [DecidableEq I] (b : ∀ i, Domain (B i))
    (pick : ∀ i, (B i → Option W) → Option W) :
    List I → ((∀ i, B i) → Option W) → Option W
  | [], accept => accept (fun i => (b i).seed)
  | i :: is, accept =>
    visit b pick is fun rest =>
      pick i fun v => accept fun j => if eq : i = j then eq ▸ v else rest j

def first (sites : Domain I) (b : ∀ i, Domain (B i))
    (pick : ∀ i, (B i → Option W) → Option W) (accept : (∀ i, B i) → Option W) :=
  letI := sites.equal
  visit b pick (sites.enumerate ()) accept

theorem first_family (sites : Domain I) (b : ∀ i, Domain (B i))
    (pick : ∀ i, (B i → Option W) → Option W)
    (complete : ∀ i test, pick i test = ((b i).enumerate ()).findSome? test)
    (accept : (∀ i, B i) → Option W) :
    first sites b pick accept = ((family sites b).enumerate ()).findSome? accept := by
  letI := sites.equal
  change visit b pick (sites.enumerate ()) accept = (rows b (sites.enumerate ())).findSome? accept
  induction sites.enumerate () generalizing accept with
  | nil => simp [visit,rows]
  | cons i is ih =>
    simp only [visit,ih,rows,find_flatMap,List.findSome?_map,complete,Function.comp_def]

theorem first_arrow (a : Domain X) (b : Domain Y) (pick : (Y → Option W) → Option W)
    (complete : ∀ test, pick test = (b.enumerate ()).findSome? test)
    (accept : (X → Y) → Option W) :
    first a (fun _ => b) (fun _ => pick) accept =
      ((a.arrow b).enumerate ()).findSome? accept := by
  rw [first_family a _ _ (fun _ => complete),Domain.enumerate_arrow]
  letI := a.equal
  congr 1
  change rows (fun _ : X => b) (a.enumerate ()) = _
  induction a.enumerate () with
  | nil => rfl
  | cons i is ih =>
    simp only [rows,ih,List.foldr_cons]
    congr 1
    funext g
    congr 1
    funext v j
    by_cases h : i = j
    · subst j; simp
    · simp [h,Ne.symm h]

end Enumerate

variable {I : Type} {A B : I → Type}

structure Architecture (E : Type) (A B : I → Type) where
  sites : Domain I
  inputs : ∀ i, Domain (A i)
  cells : ∀ i, Domain (B i)
  view : Views E A

abbrev LocalTables (A B : I → Type) := ∀ i, B i → A i → Option (B i)

def edges (ops : LocalTables A B) : Family B A :=
  fun i u a v => ops i u a = some v

theorem deterministic (ops : LocalTables A B) (i) : Deterministic (edges ops i) :=
  fun _ _ _ _ l r => Option.some.inj (l.symm.trans r)

private theorem represent {part : Family B A} (det : ∀ i, Deterministic (part i)) :
    ∃ ops : LocalTables A B, edges ops = part := by
  classical
  let ops : LocalTables A B :=
    fun i u a => if h : ∃ v, part i u a v then some h.choose else none
  refine ⟨ops,?_⟩
  funext i u a v
  apply propext
  unfold edges ops
  split
  · rename_i h
    constructor
    · intro eq
      exact (Option.some.inj eq) ▸ h.choose_spec
    · intro act
      exact congrArg some (det i h.choose_spec act)
  · rename_i no
    exact ⟨by simp,fun act => (no ⟨v,act⟩).elim⟩

namespace Architecture
variable (a : Architecture E A B)

def tables : Domain (LocalTables A B) :=
  Enumerate.family a.sites fun i =>
    (a.cells i).arrow ((a.inputs i).arrow (Enumerate.optional (a.cells i)))

def states : Domain (∀ i, B i) := Enumerate.family a.sites a.cells

def joint (ops : LocalTables A B) : Table (∀ i, B i) E :=
  fun y e z => (a.sites.enumerate ()).all fun i =>
    letI := (a.cells i).equal
    match a.view i e with
    | none => decide (y i = z i)
    | some v => decide (ops i (y i) v = some (z i))

theorem joint_eq (ops : LocalTables A B) :
    behavior (a.joint ops) = together a.view (edges ops) := by
  funext y e z
  apply propext
  simp only [behavior,joint,List.all_eq_true,together]
  constructor
  · intro run i
    have h := run i (a.sites.mem i)
    cases eq : a.view i e <;> simpa [eq,Optional,edges] using h
  · intro run i _
    have h := run i
    cases eq : a.view i e <;> simpa [eq,Optional,edges] using h

def fits (g : Graph X E) (x : X) (k : Nat) (ops : LocalTables A B) (y : ∀ i, B i) :=
  letI := g.states.equal
  letI := a.states.equal
  (solve g a.states (a.joint ops) k).any fun p => decide (p.1 = x ∧ p.2.1 = y)

theorem fits_iff (g : Graph X E) (x : X) (k : Nat) (ops : LocalTables A B) (y : ∀ i, B i) :
    a.fits g x k ops y = true ↔ ∃ R n,
      Ranked g.source (together a.view (edges ops)) R k ∧ R x y n := by
  rw [← a.joint_eq ops]
  simp only [fits,List.any_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨u,v,n⟩,mem,hu,hv⟩
    change u = x at hu
    change v = y at hv
    subst u v
    exact ⟨_,n,sound g a.states (a.joint ops) k,mem⟩
  · rintro ⟨R,n,sim,rel⟩
    exact ⟨(x,y,n),greatest sim rel,rfl,rfl⟩

/-- Solve once per table. All initial states are tested against the
    same greatest relation, in their original order. -/
private def initial (g : Graph X E) (x : X) (k : Nat) (ops : LocalTables A B) :=
  letI := g.states.equal
  letI := a.states.equal
  let ps := solve g a.states (a.joint ops) k
  ((a.states.enumerate ()).find? fun y =>
    ps.any fun p => decide (p.1 = x ∧ p.2.1 = y)).map (ops, ·)

/-- Visit sites, states and signals on demand. Stop at the first
    implementation, without allocating the product of candidate tables. -/
def synthesize (g : Graph X E) (x : X) (k : Nat) :=
  Enumerate.first a.sites (fun i =>
    (a.cells i).arrow ((a.inputs i).arrow (Enumerate.optional (a.cells i))))
    (fun i =>
      let out := Enumerate.optional (a.cells i)
      Enumerate.first (a.cells i) (fun _ => (a.inputs i).arrow out) fun _ =>
        Enumerate.first (a.inputs i) (fun _ => out) fun _ =>
          (out.enumerate ()).findSome?)
    (a.initial g x k)

/-- Exact equality to exhaustive search, including the chosen table and
    initial state when several solutions exist. -/
theorem synthesize_eq (g : Graph X E) (x : X) (k : Nat) :
    a.synthesize g x k =
      ((a.tables.pair a.states).enumerate ()).find? fun c => a.fits g x k c.1 c.2 := by
  unfold synthesize
  rw [Enumerate.first_family]
  · change (a.tables.enumerate ()).findSome? (a.initial g x k) =
      ((a.tables.enumerate ()).flatMap fun ops =>
        (a.states.enumerate ()).map (ops, ·)).find? _
    rw [List.find?_flatMap]
    simp only [List.find?_map]
    rfl
  · intro i
    apply Enumerate.first_arrow
    apply Enumerate.first_arrow
    intro test
    rfl

theorem implements (h : a.synthesize g x k = some pair) :
    ∃ R n, Ranked g.source (together a.view (edges pair.1)) R k ∧ R x pair.2 n := by
  rw [synthesize_eq] at h
  have hit := List.find?_some h
  exact (a.fits_iff g x k _ _).mp hit

/-- Success and failure are exact for these domains, including among
    implementations presented as arbitrary deterministic relations. -/
theorem synthesize_iff (g : Graph X E) (x : X) (k : Nat) :
    (a.synthesize g x k).isSome = true ↔ Distributed g.source x a.view B k := by
  rw [synthesize_eq,List.find?_isSome]
  constructor
  · rintro ⟨⟨ops,y⟩,_,fit⟩
    obtain ⟨R,n,sim,rel⟩ := (a.fits_iff g x k ops y).mp fit
    exact ⟨_,y,R,n,deterministic ops,sim,rel⟩
  · rintro ⟨part,y,R,n,det,sim,rel⟩
    obtain ⟨ops,rfl⟩ := represent det
    exact ⟨(ops,y),(a.tables.pair a.states).mem _,(a.fits_iff _ _ _ _ _).mpr ⟨R,n,sim,rel⟩⟩

end Architecture
end Koto.Observation.Search
