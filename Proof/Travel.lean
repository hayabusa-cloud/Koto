import Proof.SplitWork

/-! A cell carries its identity even when empty. Exchanging whole
cells through private registers leaves the client's logical store
unchanged. An arbitrary number of registers is allowed in the lower bound. -/
namespace Koto.Travel

abbrev Loc (A H : Type) := Sum A H
abbrev Table (A H : Type) := Loc A H → Option A
abbrev Op (A H : Type) := A × H

variable {A H W : Type} [DecidableEq A] [DecidableEq H]
  {p q : Table A H} {a x y : A} {h : H} {ops more : List (Op A H)}

def start : Table A H
  | .inl x => some x
  | .inr _ => none

def swap (m : Loc A H → W) (u : Op A H) : Loc A H → W
  | .inl x => if u.1 = x then m (.inr u.2) else m (.inl x)
  | .inr h => if u.2 = h then m (.inl u.1) else m (.inr h)

theorem undo (m : Loc A H → W) (u : Op A H) : swap (swap m u) u = m := by
  funext i
  cases i <;> simp only [swap] <;> split <;> simp_all [eq_comm]

def run (p : Table A H) (ops : List (Op A H)) := ops.foldl swap p

theorem seq (p : Table A H) (ops more : List (Op A H)) :
    run p (ops ++ more) = run (run p ops) more := List.foldl_append

theorem idle (off : x ∉ ops.map Prod.fst) :
    run p ops (.inl x) = p (.inl x) := by
  induction ops generalizing p with
  | nil => rfl
  | cons u us ih =>
    simp only [List.map_cons,List.mem_cons,not_or] at off
    exact (ih (p := swap p u) off.2).trans (by simp [swap,Ne.symm off.1])

/-- A deployment supplies disjoint cycles. Omitted addresses stay put. -/
structure Cycle (A : Type) where
  first : A
  second : A
  rest : List A

def Cycle.cells (c : Cycle A) := c.first :: c.second :: c.rest
def Cycle.walk (c : Cycle A) := c.cells ++ [c.first]
def Cycle.code (c : Cycle A) (h : H) : List (Op A H) := c.walk.map (fun x => (x,h))

def compile (cs : List (Cycle A)) (h : H) := cs.flatMap (fun c => c.code h)
def bill (cs : List (Cycle A)) := (cs.flatMap Cycle.cells).length + cs.length
def Separate (cs : List (Cycle A)) := (cs.flatMap Cycle.cells).Nodup

/-- Each consecutive pair in the closed walk specifies a
source and its requested destination. -/
def turns (xs : List A) : List (A × A) := xs.zip xs.tail

def Rotated (c : Cycle A) (p : Table A H) :=
  ∀ x y, (x,y) ∈ turns c.walk → p (.inl y) = some x

def Installs (cs : List (Cycle A)) (p : Table A H) :=
  (∀ c ∈ cs, Rotated c p) ∧ (∀ x, x ∉ cs.flatMap Cycle.cells → p (.inl x) = some x) ∧
    ∀ h, p (.inr h) = none

variable {cs : List (Cycle A)} {c : Cycle A}

omit [DecidableEq A] [DecidableEq H] in
theorem cost (cs : List (Cycle A)) (h : H) : (compile cs h).length = bill cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [compile,List.flatMap_cons,List.length_append,Cycle.code,List.length_map,
      Cycle.walk,bill,List.length_cons,List.length_nil] at *
    omega

omit [DecidableEq A] in
private theorem endpoints {l : List A} (e : (x,y) ∈ turns l) : x ∈ l ∧ y ∈ l := by
  have m := List.of_mem_zip e
  exact ⟨m.1,List.mem_of_mem_tail m.2⟩

omit [DecidableEq A] in
private theorem covered {l : List A} (u : A) (m : y ∈ l) :
    ∃ x, (x,y) ∈ turns (u::l) := by
  induction l generalizing u with
  | nil => contradiction
  | cons v l ih =>
    rcases List.mem_cons.mp m with eq|m
    · subst y; exact ⟨u,List.mem_cons_self⟩
    obtain ⟨x,h⟩ := ih v m
    exact ⟨x,List.mem_cons_of_mem _ h⟩

omit [DecidableEq A] in
private theorem distinct {l : List A} (nd : (x::l).Nodup) (last : l ≠ [] ∨ x ≠ a)
    (off : a ∉ l) (e : (y,y) ∈ turns (x::(l ++ [a]))) : False := by
  induction l generalizing x with
  | nil =>
    simp [turns] at e
    exact last.elim (· rfl) (fun h => h (e.1.symm.trans e.2))
  | cons v l ih =>
    have n := List.nodup_cons.mp nd
    rcases List.mem_cons.mp e with eq|e
    · exact n.1 (List.mem_cons.mpr (.inl ((Prod.mk.inj eq).1.symm.trans (Prod.mk.inj eq).2)))
    simp only [List.mem_cons,not_or] at off
    exact ih n.2 (.inr (Ne.symm off.1)) off.2 e

private theorem follow (xs : List A) (u last : A)
    (nd : (xs ++ [last]).Nodup) (head : p (.inr h) = some u)
    (old : ∀ x ∈ xs, p (.inl x) = some x) (hole : p (.inl last) = none) :
    let q := run p ((xs ++ [last]).map fun x => (x,h))
    q (.inr h) = none ∧ ∀ x y, (x,y) ∈ turns (u::(xs ++ [last])) → q (.inl y) = some x := by
  induction xs generalizing u p with
  | nil =>
    refine ⟨by simpa [run,swap] using hole,?_⟩
    intro x y e
    simp [turns] at e
    obtain ⟨rfl,rfl⟩ := e
    simpa [run,swap] using head
  | cons a xs ih =>
    have n := List.nodup_cons.mp nd
    have i := ih (p := swap p (a,h)) a n.2 (by simpa [swap] using old a (by simp))
      (fun x m => by
        have ne : a ≠ x := fun eq => n.1 (eq.symm ▸ List.mem_append_left _ m)
        simpa [swap,ne] using old x (by simp [m]))
      (by have ne : a ≠ last := fun eq => n.1 (by simp [eq])
          simpa [swap,ne] using hole)
    refine ⟨i.1,?_⟩
    intro x y e
    rcases List.mem_cons.mp e with eq|e
    · have same := Prod.mk.inj eq
      rw [same.1,same.2]
      have off : a ∉ (((xs ++ [last]).map (fun x => (x,h))).map Prod.fst) := by
        simpa [List.map_map,Function.comp_def] using n.1
      exact (idle (p := swap p (a,h)) off).trans (by simpa [swap] using head)
    exact i.2 x y e

omit [DecidableEq A] in
private theorem enters (m : y ∈ c.cells) : ∃ x, (x,y) ∈ turns c.walk := by
  apply covered c.first
  simpa [Cycle.cells,or_comm,or_left_comm,or_assoc] using m

omit [DecidableEq A] in
private theorem onWalk : x ∈ c.walk ↔ x ∈ c.cells := by
  simp [Cycle.walk,Cycle.cells,or_comm,or_left_comm]

omit [DecidableEq A] [DecidableEq H] in
private theorem target (ok : Rotated c p) (nd : c.cells.Nodup) (m : y ∈ c.cells) :
    p (.inl y) ≠ some y ∧ ∃ x ∈ c.cells, p (.inl y) = some x := by
  obtain ⟨x,e⟩ := enters m
  have ne : x ≠ y := by
    rintro rfl
    exact distinct (x := c.first) (l := c.second::c.rest) nd
      (.inl (by simp)) (List.nodup_cons.mp nd).1 e
  exact ⟨by rw [ok _ _ e];exact fun h => ne (Option.some.inj h),
    x,onWalk.mp (endpoints e).1,ok _ _ e⟩

omit [DecidableEq A] [DecidableEq H] in
private theorem used (h : H) : x ∈ (c.code h).map Prod.fst ↔ x ∈ c.cells := by
  simpa [Cycle.code,List.map_map,Function.comp_def] using (onWalk (c := c) (x := x))

omit [DecidableEq A] [DecidableEq H] in
private theorem scope (h : H) : x ∈ (compile cs h).map Prod.fst ↔ x ∈ cs.flatMap Cycle.cells := by
  induction cs with
  | nil => simp [compile]
  | cons c cs ih =>
    change x ∈ (c.code h ++ compile cs h).map Prod.fst ↔ _
    simp only [List.map_append,List.mem_append,used,ih,List.flatMap_cons]

private theorem single (nd : c.cells.Nodup) (init : ∀ x ∈ c.cells, p (.inl x) = some x)
    (rest : ∀ h, p (.inr h) = none) (h : H) :
    Rotated c (run p (c.code h)) ∧ ∀ k, run p (c.code h) (.inr k) = none := by
  obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
  have n : ((c.second::c.rest) ++ [c.first]).Nodup := by
    exact List.nodup_append.mpr ⟨tail,by simp,fun x m y u eq => by
      simp at u; exact fresh (u ▸ eq ▸ m)⟩
  have done := follow (p := swap p (c.first,h)) (h := h) _ c.first c.first n
    (by simpa [swap] using init c.first (by simp [Cycle.cells]))
    (fun x m => by
      have ne : c.first ≠ x := fun e => fresh (e.symm ▸ m)
      simpa [swap,ne] using init x (List.mem_cons_of_mem _ m))
    (by simp [swap,rest])
  refine ⟨done.2,?_⟩
  intro k
  by_cases same : h = k
  · subst k; exact done.1
  suffices aux : ∀ (xs : List A) (p : Table A H),
      run p (xs.map (fun x => (x,h))) (.inr k) = p (.inr k) from
    (aux c.walk p).trans (rest k)
  intro xs m
  induction xs generalizing m with
  | nil => rfl
  | cons a l ih => exact (ih (swap m (a,h))).trans (by simp [swap,same])

theorem install (nd : Separate cs) (h : H) : Installs cs (run start (compile cs h)) := by
  suffices go : ∀ p : Table A H, (∀ x ∈ cs.flatMap Cycle.cells, p (.inl x) = some x) →
      (∀ k, p (.inr k) = none) →
      (∀ c ∈ cs, Rotated c (run p (compile cs h))) ∧
      (∀ k, run p (compile cs h) (.inr k) = none) by
    have r := go start (fun _ _ => rfl) (fun _ => rfl)
    exact ⟨r.1,fun _ off => idle (fun m => off ((scope h).mp m)),r.2⟩
  induction cs with
  | nil => exact fun _ _ rest => ⟨by simp,rest⟩
  | cons c cs ih =>
    obtain ⟨n,d,dis⟩ := List.nodup_append.mp nd
    intro p init rest
    have a := single n (fun x m => init x (List.mem_append_left _ m)) rest h
    have b := ih d (run p (c.code h)) (fun x m => by
      rw [idle (fun e => dis x ((used h).mp e) x m rfl)]
      exact init x (List.mem_append_right _ m)) a.2
    rw [show compile (c::cs) h = c.code h ++ compile cs h from rfl,seq]
    refine ⟨?_,b.2⟩
    intro v m
    rcases List.mem_cons.mp m with rfl|m
    · intro x y e
      rw [idle (fun u => dis _ (onWalk.mp (endpoints e).2) _ ((scope h).mp u) rfl)]
      exact a.1 _ _ e
    exact b.1 v m

/-- Fixed point outside a cycle, every register and every other
address still foreign to it. This invariant holds until first touch. -/
def Fresh (c : Cycle A) (p : Table A H) :=
  (∀ x ∈ c.cells, p (.inl x) = some x) ∧
    ∀ x ∈ c.cells, ∀ i, p i = some x → i = .inl x

private theorem away {op : Op A H} (fresh : Fresh c p) (off : op.1 ∉ c.cells) :
    Fresh c (swap p op) := by
  refine ⟨fun x m => ?_,?_⟩
  · have ne : op.1 ≠ x := fun eq => off (eq.symm ▸ m)
    simpa [swap,ne] using fresh.1 x m
  intro x m i eq
  cases i with
  | inl a =>
    simp only [swap] at eq
    split at eq
    · cases fresh.2 x m _ eq
    exact fresh.2 x m _ eq
  | inr h =>
    simp only [swap] at eq
    split at eq
    · have same := Sum.inl.inj (fresh.2 x m _ eq)
      exact False.elim (off (same.symm ▸ m))
    exact fresh.2 x m _ eq

private theorem touches (nd : c.cells.Nodup) (f : Fresh c p) (ok : Rotated c (run p ops)) :
    c.cells.length + 1 ≤ (ops.filter (fun u => decide (u.1 ∈ c.cells))).length := by
  induction ops generalizing p with
  | nil =>
    have m : c.first ∈ c.cells := by simp [Cycle.cells]
    exact False.elim ((target ok nd m).1 (f.1 _ m))
  | cons u us ih =>
    by_cases on : u.1 ∈ c.cells
    · let l := us.filter (fun v => decide (v.1 ∈ c.cells))
      have hit : c.cells ⊆ l.map Prod.fst := by
        intro x m
        obtain ⟨ne,y,n,eq⟩ := target ok nd m
        have used : x ∈ us.map Prod.fst := by
          apply Classical.byContradiction
          intro off
          have fixed : run p (u::us) (.inl x) = swap p u (.inl x) := idle off
          rw [fixed] at ne eq
          by_cases same : u.1 = x
          · rw [swap,ite_eq_left same] at eq
            cases f.2 y n _ eq
          exact ne (by simpa [swap,same] using f.1 _ m)
        obtain ⟨v,mem,e⟩ := List.mem_map.mp used
        exact List.mem_map.mpr ⟨v,List.mem_filter.mpr ⟨mem,decide_eq_true (e.symm ▸ m)⟩,e⟩
      have le := nd.length_le_of_subset hit
      simpa [on,l] using Nat.succ_le_succ le
    simpa [on] using ih (away f on) ok

omit [DecidableEq H] in
private theorem count {cs : List (Cycle A)} (ok : Separate (c::cs)) (os : List (Op A H)) :
    (os.filter (fun u => decide (u.1 ∈ c.cells))).length +
    (os.filter (fun u => decide (u.1 ∈ cs.flatMap Cycle.cells))).length =
    (os.filter (fun u => decide (u.1 ∈ (c::cs).flatMap Cycle.cells))).length := by
  induction os with
  | nil => rfl
  | cons u l ih =>
    by_cases m : u.1 ∈ c.cells
    · have n : u.1 ∉ cs.flatMap Cycle.cells :=
        fun h => (List.nodup_append.mp ok).2.2 _ m _ h rfl
      simp only [List.filter_cons,decide_eq_true_eq] at *
      simp [m,n] at ih ⊢
      omega
    simp only [List.filter_cons,decide_eq_true_eq]
    by_cases n : u.1 ∈ cs.flatMap Cycle.cells <;>
      simp only [List.flatMap_cons,List.mem_append,m,n,false_or,ite_true,ite_false,
        List.length_cons] at ih ⊢ <;> omega

/-- Even an arbitrary interleaving using many private registers needs
one extra exchange per nontrivial cycle. Foreign addresses are allowed. -/
theorem lower (nd : Separate cs) (ok : ∀ c ∈ cs, Rotated c (run start ops)) :
    bill cs ≤ ops.length := by
  suffices h : bill cs ≤
      (ops.filter (fun u => decide (u.1 ∈ cs.flatMap Cycle.cells))).length from
    Nat.le_trans h (List.length_filter_le _ _)
  induction cs with
  | nil => simp [bill]
  | cons c cs ih =>
    rw [← count nd]
    have h : Fresh c (start : Table A H) := by
      refine ⟨fun _ _ => rfl,?_⟩
      intro x _ i e
      cases i <;> simp_all only [start,Option.some.injEq,reduceCtorEq]
    have n := List.nodup_append.mp nd
    have one := touches n.1 h (ok c (by simp))
    have tail := ih n.2.1 (fun _ m => ok _ (List.mem_cons_of_mem _ m))
    simp only [bill,List.flatMap_cons,List.length_append,List.length_cons] at tail ⊢
    omega

theorem optimal (nd : Separate cs) (h : H) :
    Installs cs (run start (compile cs h)) ∧
    ∀ ops : List (Op A H), Installs cs (run start ops) → (compile cs h).length ≤ ops.length :=
  ⟨install nd h,fun _ ok => (cost _ _).symm ▸ lower nd ok.1⟩

/-- All intermediate shared positions are either the original one
or an endpoint prescribed by a cycle. A held token has no shared
position until the next exchange. -/
def Corridor (allow : A → A → Prop) (p : Table A H) (ops : List (Op A H)) :=
  ∀ l t, ops = l ++ t → ∀ a i, run p l (.inl i) = some a → allow a i

def Route (cs : List (Cycle A)) (a i : A) :=
  a = i ∨ ∃ c ∈ cs, (a,i) ∈ turns c.walk

variable {allow : A → A → Prop}

theorem split :
    Corridor allow p (ops ++ more) ↔
      Corridor allow p ops ∧ Corridor allow (run p ops) more := by
  constructor
  · intro ok
    refine ⟨fun l t e => ok l (t ++ more) (by rw [e,List.append_assoc]),?_⟩
    intro l t e a i pos
    exact ok (ops ++ l) t (by rw [e,List.append_assoc]) a i (by rw [seq]; exact pos)
  rintro ⟨a,b⟩ l t eq x i pos
  rcases List.append_eq_append_iff.mp eq with ⟨m,e,d⟩|⟨m,e,_⟩
  · rw [e,seq] at pos
    exact b m t d x i pos
  exact a l m e x i pos

private theorem next {u : Op A H} (ok : Corridor allow p (u::ops)) :
    Corridor allow (swap p u) ops :=
  fun l t e => ok (u::l) t (by rw [e];rfl)

private theorem insert {u : Op A H}
    (first : ∀ a i, p (.inl i) = some a → allow a i)
    (after : Corridor allow (swap p u) ops) : Corridor allow p (u::ops) := by
  intro l t e
  cases l with
  | nil => exact first
  | cons v l =>
    obtain ⟨rfl,rfl⟩ := List.cons.inj e
    exact after l t rfl

private theorem segment (xs : List A) (u last : A) (nd : (xs ++ [last]).Nodup)
    (first : ∀ a i, p (.inl i) = some a → allow a i)
    (head : p (.inr h) = some u)
    (old : ∀ x ∈ xs, p (.inl x) = some x)
    (edges : ∀ a i, (a,i) ∈ turns (u::(xs ++ [last])) → allow a i) :
    Corridor allow p ((xs ++ [last]).map (fun x => (x,h))) := by
  have after {p : Table A H} {u : A}
      (first : ∀ a i, p (.inl i) = some a → allow a i) (head : p (.inr h) = some u)
      (i : A) (edge : allow u i) : ∀ v j,
      swap p (i,h) (.inl j) = some v → allow v j := by
    intro v j eq
    by_cases same : i = j
    · subst j
      simp [swap,head] at eq
      exact eq ▸ edge
    exact first v j (by simpa [swap,same] using eq)
  induction xs generalizing u p with
  | nil =>
    apply insert first
    intro l t eq
    simp at eq
    rw [eq.1]
    exact after first head _ (edges _ _ List.mem_cons_self)
  | cons a xs ih =>
    have n := List.nodup_cons.mp nd
    apply insert first
    refine ih a n.2 (after first head _ (edges _ _ List.mem_cons_self))
      (by simpa [swap] using old a (by simp)) ?_ ?_
    · intro x m
      have ne : a ≠ x := fun e => n.1 (e.symm ▸ List.mem_append_left _ m)
      simpa [swap,ne] using old x (List.mem_cons_of_mem _ m)
    · exact fun _ _ m => edges _ _ (List.mem_cons_of_mem _ m)

private theorem path (nd : Separate cs)
    (first : ∀ a i, p (.inl i) = some a → allow a i)
    (old : ∀ a ∈ cs.flatMap Cycle.cells, p (.inl a) = some a)
    (free : ∀ h, p (.inr h) = none)
    (edges : ∀ c ∈ cs, ∀ a i, (a,i) ∈ turns c.walk → allow a i) :
    Corridor allow p (compile cs h) := by
  induction cs generalizing p with
  | nil =>
    intro l t e
    simp [compile] at e
    rw [e.1]
    exact first
  | cons c cs ih =>
    obtain ⟨n,d,dis⟩ := List.nodup_append.mp nd
    have neu : ∀ x ∈ c.cells, p (.inl x) = some x :=
      fun _ m => old _ (List.mem_append_left _ m)
    obtain ⟨fr,tail⟩ := List.nodup_cons.mp n
    have m : ((c.second::c.rest) ++ [c.first]).Nodup := by
      exact List.nodup_append.mpr ⟨tail,by simp,fun x u y v e => by
        simp at v; exact fr (v ▸ e ▸ u)⟩
    have one : Corridor allow p (c.code h) := by
      apply insert first
      refine segment _ c.first _ m ?_ (by simpa [swap] using neu c.first (by simp [Cycle.cells]))
        ?_ (edges c (by simp))
      · intro a i pos
        by_cases same : c.first = i
        · simp [swap,same,free] at pos
        exact first _ _ (by simpa [swap,same] using pos)
      intro x mem
      have ne : c.first ≠ x := fun eq => fr (eq.symm ▸ mem)
      simpa [swap,ne] using neu x (List.mem_cons_of_mem _ mem)
    rw [show compile (c::cs) h = c.code h ++ compile cs h from rfl,split]
    refine ⟨one,ih d (one _ [] (List.append_nil _).symm) ?_ (single n neu free h).2
      (fun _ u => edges _ (List.mem_cons_of_mem _ u))⟩
    intro x mem
    rw [idle (fun e => dis x ((used h).mp e) _ mem rfl)]
    exact old x (List.mem_append_right _ mem)

theorem probes (nd : Separate cs) (h : H) : Corridor (Route cs) start (compile cs h) :=
  path nd (fun _ _ e => .inl (Option.some.inj e).symm) (fun _ _ => rfl)
    (fun _ => rfl) (fun c m _ _ e => .inr ⟨c,m,e⟩)

/-- Least set of fixed probe addresses when a mover may pause after
any instruction. An allowance means that an access can try that cell. -/
theorem exactRoutes (nd : Separate cs) (h : H) :
    Corridor allow start (compile cs h) ↔ ∀ a i, Route cs a i → allow a i := by
  constructor
  · intro ok a i e
    rcases e with rfl|⟨c,m,t⟩
    · exact ok [] _ rfl a a rfl
    exact ok _ [] (List.append_nil _).symm _ _ ((install nd h).1 _ m _ _ t)
  exact fun inc l t e a i m => inc a i (probes nd h l t e a i m)

def Own (p : Table A H) :=
  (∀ a, ∃ i, p i = some a) ∧ ∀ a i j, p i = some a → p j = some a → i = j

omit [DecidableEq A] [DecidableEq H] in
theorem owner : Own (start : Table A H) := by
  refine ⟨fun a => ⟨.inl a,rfl⟩,?_⟩
  intro a i j u v
  cases i <;> cases j <;> simp [start] at u v ⊢ <;> exact u.trans v.symm

theorem transfer (own : Own p) (op : Op A H) : Own (swap p op) := by
  let f := swap (fun i : Loc A H => i) op
  have perm : ∀ i, f (f i) = i := by
    intro i
    cases i with
    | inl a => by_cases eq : op.1 = a <;> simp [f,swap,eq]
    | inr k => by_cases eq : op.2 = k <;> simp [f,swap,eq]
  have eq : ∀ i, swap p op i = p (f i) := by
    intro i;cases i <;> simp only [f,swap] <;> split <;> rfl
  constructor
  · intro a
    obtain ⟨i,m⟩ := own.1 a
    exact ⟨f i,by rw [eq,perm,m]⟩
  intro a i j u v
  rw [eq] at u v
  have m := own.2 a _ _ u v
  exact (perm i).symm.trans ((congrArg f m).trans (perm j))

variable {V X S L M : Type}

/-- Client state, placement (ghost), concrete contents and the pending
exchange stream. 'none' at the outer level denotes the moving hole. -/
structure Bus (X A H V : Type) where
  client : X
  place : Table A H
  ram : Loc A H → Option (A × V)
  todo : List (Op A H)

variable {t u : Bus X A H V} {v : X → A → V} {x y : X} {l : Option L} {i : A}

def pack (p : Table A H) (f : A → V) : Loc A H → Option (A × V) :=
  fun i => (p i).map (fun k => (k,f k))

def load (v : X → A → V) (x : X) (ops : List (Op A H)) : Bus X A H V :=
  ⟨x,start,pack start (v x),ops⟩

def Move (t : Bus X A H V) (op : Op A H) (rest : List (Op A H)) : Bus X A H V :=
  ⟨t.client,swap t.place op,swap t.ram op,rest⟩

def write (t : Bus X A H V) (x : X) (i : A) (w : A × V) : Bus X A H V :=
  { t with client := x
           ram := fun j => if Sum.inl i = j then some w else t.ram j }

def Ready (allow : A → A → Prop) (v : X → A → V) (target : Table A H)
    (t : Bus X A H V) :=
  Own t.place ∧ t.ram = pack t.place (v t.client) ∧ Corridor allow t.place t.todo ∧
    run t.place t.todo = target ∧ ∀ h, target (.inr h) = none

variable {target : Table A H}

theorem boot (nd : Separate cs) (h : H) (v : X → A → V) (x : X) :
    Ready (Route cs) v (run start (compile cs h)) (load v x (compile cs h)) :=
  ⟨owner,rfl,probes nd h,rfl,(install nd h).2.2⟩

theorem advance {op : Op A H} (ok : Ready allow v target t) (e : t.todo = op::ops) :
    Ready allow v target (Move t op ops) := by
  obtain ⟨own,ram,corr,goal,free⟩ := ok
  rw [e] at corr goal
  refine ⟨transfer own op,?_,next corr,goal,free⟩
  funext j
  cases j <;> simp only [Move,ram,pack,swap] <;> split <;> rfl

theorem locate (ok : Ready allow v target t) :
    t.ram (.inl i) = some (a,w) ↔ t.place (.inl i) = some a ∧ v t.client a = w := by
  rw [ok.2.1]
  simp [pack]
  grind

theorem parked (ok : Ready allow v target t) (nil : t.todo = []) (a : A) :
    ∃ i, allow a i ∧ t.ram (.inl i) = some (a,v t.client a) := by
  obtain ⟨own,ram,corr,goal,free⟩ := ok
  obtain ⟨i,h⟩ := own.1 a
  cases i with
  | inl i =>
    exact ⟨i,corr [] _ rfl _ _ h,by simp [ram,pack,h]⟩
  | inr i =>
    rw [nil] at goal
    change t.place = target at goal
    simp [goal,free] at h

def Only (v : X → A → V) (x y : X) (a : A) :=
  ∀ k, k ≠ a → v y k = v x k

theorem update (ok : Ready allow v target t) (single : Only v t.client y a)
    (hit : t.ram (.inl i) = some (a,v t.client a)) :
    Ready allow v target (write t y i (a,v y a)) := by
  have whereAt := ((locate ok).mp hit).1
  obtain ⟨own,ram,corr,goal,free⟩ := ok
  refine ⟨own,?_,corr,goal,free⟩
  funext j
  by_cases here : Sum.inl i = j
  · subst j; simp [write,pack,whereAt]
  have no : t.place j ≠ some a := fun m => here (own.2 a _ _ whereAt m)
  simp only [write,ite_eq_right here,ram,pack]
  cases e : t.place j with
  | none => rfl
  | some b =>
    have ne : b ≠ a := fun eq => no (eq ▸ e)
    simp [single b ne]

open Koto.SplitWork
variable {host : Host X L M} {m : M} {law : Law S L} {R : X → S → Prop}
  {due : X → Nat} {price : L → Nat}

inductive Step (host : Host X L M) (allow : A → A → Prop) (v : X → A → V) :
    Host (Bus X A H V) L M
  | move {t : Bus X A H V} {op rest m} : t.todo = op::rest →
      Step host allow v m t none (Move t op rest)
  | localStep {t : Bus X A H V} {m l y} : host m t.client l y → v y = v t.client →
      Step host allow v m t l {t with client := y}
  | cas {t : Bus X A H V} {m l y a i} : host m t.client l y → Only v t.client y a →
      allow a i → t.ram (.inl i) = some (a,v t.client a) →
      Step host allow v m t l (write t y i (a,v y a))

def relation (R : X → S → Prop) (allow : A → A → Prop) (v : X → A → V)
    (target : Table A H) (t : Bus X A H V) (s : S) :=
  R t.client s ∧ Ready allow v target t

def work (due : X → Nat) (t : Bus X A H V) := due t.client + t.todo.length

def OneCell (host : Host X L M) (R : X → S → Prop) (v : X → A → V) :=
  ∀ {x s m l y}, R x s → host m x l y → v y = v x ∨ ∃ a, Only v x y a

private theorem localReady (ok : Ready allow v target t) (e : v y = v t.client) :
    Ready allow v target {t with client := y} :=
  ⟨ok.1,by simpa only [e] using ok.2.1,ok.2.2⟩

private theorem liftStep (dest : X) {s : S} (one : OneCell host R v)
    (rel : relation R allow v target t s) (nil : t.todo = []) (step : host m t.client l dest) :
    ∃ u, Step host allow v m t l u ∧ u.client = dest ∧ Ready allow v target u := by
  rcases one rel.1 step with e|⟨a,h⟩
  · exact ⟨_,.localStep step e,rfl,localReady rel.2 e⟩
  obtain ⟨i,path,hit⟩ := parked rel.2 nil a
  exact ⟨_,.cas step h path hit,rfl,update rel.2 h hit⟩

/-- Arbitrary clients that touch at most one cell per transition
retain their public behavior. No quiescence precondition on the
start of the relocation. -/
theorem refine (base : Refines law host R due price) (one : OneCell host R v)
    (allow : A → A → Prop) (target : Table A H) :
    Refines law (Step host allow v) (relation R allow v target) (work due) price where
  hide := by
    rintro t s m u ⟨b,ok⟩ e
    cases e with
    | move eq =>
      exact ⟨⟨b,advance ok eq⟩,by simp [work,Move,eq,Nat.add_assoc]⟩
    | localStep e eq =>
      obtain ⟨b',pay⟩ := base.hide b e
      exact ⟨⟨b',localReady ok eq⟩,by simp [work,pay];omega⟩
    | cas e only _ hit =>
      obtain ⟨b',pay⟩ := base.hide b e
      exact ⟨⟨b',update ok only hit⟩,by simp [work,write,pay];omega⟩
  showStep := by
    rintro t s m u a ⟨b,ok⟩ e
    cases e with
    | localStep e eq =>
      obtain ⟨s',out,b',pay⟩ := base.showStep b e
      exact ⟨s',out,⟨b',localReady ok eq⟩,by simp [work,pay];omega⟩
    | cas e only _ hit =>
      obtain ⟨s',out,b',pay⟩ := base.showStep b e
      exact ⟨s',out,⟨b',update ok only hit⟩,by simp [work,write,pay];omega⟩
  progress := by
    intro t s rel pos m
    cases eq : t.todo with
    | cons x xs => exact ⟨_,.move eq⟩
    | nil =>
      obtain ⟨u,e⟩ := base.progress rel.1 (by simpa [work,eq] using pos) m
      obtain ⟨_,a,_⟩ := @liftStep A H _ _ allow V X S L M t v none target host m R u s one rel eq e
      exact ⟨_,a⟩
  offer := by
    intro t s a u rel zero out m
    simp [work] at zero
    obtain ⟨y,e,b⟩ := base.offer rel.1 zero.1 out m
    obtain ⟨t',a',eq,ok⟩ := @liftStep A H _ _ allow V X S L M t v (some a) target host m R y s one rel zero.2 e
    exact ⟨t',a',eq.symm ▸ b,ok⟩

/-- Exact local obstruction. A client changing one logical word
can take its step immediately iff that word is in shared memory.
An unrelated held word never blocks this access. -/
theorem accessible (ok : Ready allow v target t) (step : host m t.client l y)
    (atOne : Only v t.client y a) (diff : v y a ≠ v t.client a) :
    (∃ u, Step host allow v m t l u ∧ u.client = y) ↔ ∃ i, t.place (.inl i) = some a := by
  constructor
  · rintro ⟨u,h,rfl⟩
    cases h with
    | move => exact False.elim (diff rfl)
    | localStep _ same => exact False.elim (diff (congrFun same a))
    | @cas _ _ _ z b i _ localAt _ hit =>
      have eq : a = b := Classical.byContradiction fun ne => diff (localAt _ ne)
      subst b
      exact ⟨_,((locate ok).mp hit).1⟩
  rintro ⟨i,pos⟩
  have permitted := ok.2.2.1 [] _ rfl a i pos
  exact ⟨_,.cas step atOne permitted ((locate ok).mpr ⟨pos,rfl⟩),rfl⟩

end Koto.Travel
