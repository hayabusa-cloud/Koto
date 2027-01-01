import ServicePath

/-! Contextual refinement at a fixed deadline and supplementary capacity.
A context contributes its own local programs. It shares the ticket
namespace with the component and may also introduce fresh actions.
The observer asks whether their joint installation is feasible. -/
namespace Koto.ServiceContext
open ServiceHandoff ServicePath
open scoped Classical
variable {A B S T : Type} {q h n : Nat}

abbrev Ranks (q h : Nat) := Fin q → Fin h

def Extends (u v : Ranks q h) := ∀ i, ∃ j, u i = v j

def Full (d : Table A q h) :=
  ∀ a (v : Ranks q h), Extends (d a) v → Extends v (d a)

private noncomputable def image (u : Ranks q h) :=
  (List.finRange h).filter (fun t => decide (∃ i, t = u i))

private theorem inside (u : Ranks q h) (t) : t ∈ image u ↔ ∃ i, t = u i := by
  simp [image,List.mem_finRange]

private theorem sub {u v : Ranks q h} (e : Extends u v) :
    (image u).Sublist (image v) := by
  unfold image
  generalize List.finRange h = xs
  induction xs with
  | nil => exact .slnil
  | cons x xs ih =>
    by_cases a : ∃ i, x = u i
    · obtain ⟨i,rfl⟩ := a
      have p : ∃ j, u i = u j := ⟨i,rfl⟩
      simpa [p,e i] using ih.cons_cons (u i)
    by_cases b : ∃ j, x = v j
    · simpa [a,b] using ih.cons x
    simpa [a,b] using ih

theorem fill (u : Ranks q h) :
    ∃ v, Extends u v ∧ ∀ w, Extends v w → Extends w v := by
  let P (m : Nat) := ∃ v, Extends u v ∧ h - (image v).length = m
  obtain ⟨_,⟨v,ok,rfl⟩,low⟩ := least (P := P)
    (n := h - (image u).length) ⟨u,fun i => ⟨i,rfl⟩,rfl⟩
  refine ⟨v,ok,fun w le i => ?_⟩
  have larger : Extends u w := by
    intro j
    obtain ⟨k,eq⟩ := ok j
    obtain ⟨l,eq'⟩ := le k
    exact ⟨l,eq.trans eq'⟩
  have lim : (image w).length ≤ h := by
    simpa [image] using (List.filter_sublist (l := List.finRange h)
      (p := fun t => decide (∃ j, t = w j))).length_le
  have := low _ ⟨w,larger,rfl⟩
  have same := (sub le).eq_of_length_le (by omega)
  apply (inside _ _).mp
  rw [same]
  exact (inside _ _).mpr ⟨i,rfl⟩

theorem saturate (d : Table A q h) : ∃ e, Full e ∧ ∀ a, Extends (d a) (e a) := by
  exact ⟨fun a => (fill (d a)).choose,fun a => (fill (d a)).choose_spec.2,
    fun a => (fill (d a)).choose_spec.1⟩

theorem transfer {d e : Table A q h} {xs} (inc : ∀ a ∈ xs, Extends (d a) (e a))
    (ok : Fits d n xs) : Fits e n xs := by
  induction xs generalizing n with
  | nil => trivial
  | cons a xs ih =>
    obtain ⟨i,lt,rest⟩ := ok
    obtain ⟨j,eq⟩ := inc a (.head _) i
    refine ⟨j,by rw [← eq]; exact lt,?_⟩
    rw [← eq]
    exact ih (fun b m => inc b (.tail _ m)) rest

variable (L M : List A → Prop)

def left (d : Table (A ⊕ B) q h) : Table A q h := fun a => d (.inl a)

def Joint (L : List A → Prop) (C : List (A ⊕ B) → Prop) (q h : Nat) :=
  ∃ d : Table (A ⊕ B) q h, Covers (left d) L ∧ Covers d C

def Refines (q h : Nat) :=
  ∀ d : Table A q h, Full d → Covers d L → Covers d M

theorem substitute (ok : Refines L M q h) (C : List (A ⊕ B) → Prop) :
    Joint L C q h → Joint M C q h := by
  rintro ⟨d,x,y⟩
  obtain ⟨e,full,inc⟩ := saturate d
  exact ⟨e,ok _ (fun a => full (.inl a))
    (fun xs m => transfer (fun a _ => inc (.inl a)) (x xs m)),
    fun xs m => transfer (fun a _ => inc a) (y xs m)⟩


/-- Count down from n-1. Use b exactly where the remaining suffix
has t letters, and one fresh private action per other position. -/
def probe (b : A) (t : Nat) : Nat → List (A ⊕ Nat)
  | 0 => []
  | n+1 => (if n = t then .inl b else .inr n) :: probe b t n

theorem length (b : A) (t n : Nat) : (probe b t n).length = n := by
  induction n <;> simp_all [probe]

theorem force {e : Table (A ⊕ Nat) q h} {b t} (lt : t < n)
    (ok : Fits e n (probe b t n)) : ∃ j, (left e b j).val = t := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [probe] at ok
    obtain ⟨j,l,rest⟩ := ok
    have v := size e rest
    rw [length] at v
    by_cases p : n = t
    · subst t
      simp only [ite_true] at v l
      exact ⟨j,by unfold left; omega⟩
    exact ih (by omega) (relax e rest (by omega))

def extend (d : Table A q h) (pos : 0 < h) : Table (A ⊕ Nat) q h
  | .inl a => d a
  | .inr i => fun _ => if l : i < h then ⟨i,l⟩ else ⟨0,pos⟩

theorem passes (d : Table A q h) (pos : 0 < h) (a : A) (i : Fin q) (le : n ≤ h) :
    Fits (extend d pos) n (probe a (d a i).val n) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    rw [probe]
    have l : n < h := le
    refine ⟨i,?_⟩
    have eq : (extend d pos (if n = (d a i).val then .inl a else .inr n) i).val = n := by
      split
      · exact Eq.symm (by assumption)
      simp [extend,l]
    rw [eq]
    exact ⟨Nat.lt_succ_self _,ih (Nat.le_of_lt l)⟩

def tests (d : Table A q h) (xs : List A) :=
  (xs.take h).flatMap fun a => (List.finRange q).map fun i => probe a (d a i).val h

theorem bounded (d : Table A q h) (xs : List A) :
    (tests d xs).length ≤ h*q ∧ ∀ ys ∈ tests d xs, ys.length = h := by
  have count (zs : List A) :
      (zs.flatMap fun a => (List.finRange q).map fun i =>
        probe a (d a i).val h).length = zs.length*q := by
    induction zs with
    | nil => simp
    | cons x l ih => simp [ih,Nat.succ_mul,Nat.add_comm]
  constructor
  · unfold tests
    rw [count,List.length_take]
    exact Nat.mul_le_mul_right _ (Nat.min_le_left _ _)
  intro ys m
  obtain ⟨b,_,v⟩ := List.mem_flatMap.mp m
  obtain ⟨i,_,eq⟩ := List.mem_map.mp v
  exact eq ▸ length b (d b i).val h

/-- If replacement loses feasibility, one failed local path generates
a finite distinguishing family. No finite-state premise on either side. -/
theorem distinguish (pos : 0 < h) (fail : ¬ Refines L M q h) :
    ∃ us : List (List (A ⊕ Nat)), us.length ≤ h*q ∧ (∀ u ∈ us, u.length = h) ∧
      Joint L (· ∈ us) q h ∧ ¬ Joint M (· ∈ us) q h := by
  obtain ⟨d,bad⟩ := Classical.not_forall.mp fail
  obtain ⟨full,deny⟩ := Classical.not_imp.mp bad
  obtain ⟨yes,no⟩ := Classical.not_imp.mp deny
  obtain ⟨xs,bad⟩ := Classical.not_forall.mp no
  obtain ⟨inM,miss⟩ := Classical.not_imp.mp bad
  refine ⟨tests d xs,(bounded d xs).1,(bounded d xs).2,⟨extend d pos,yes,?_⟩,?_⟩
  · intro ys m
    obtain ⟨b,_,v⟩ := List.mem_flatMap.mp m
    obtain ⟨i,_,eq⟩ := List.mem_map.mp v
    exact eq ▸ passes d pos b i (Nat.le_refl _)
  rintro ⟨e,win,all⟩
  have p := win _ inM
  have short := List.take_of_length_le (size _ p)
  apply miss
  refine transfer (d := left e) (fun b m => full b _ ?_) p
  intro i
  have m' : probe b (d b i).val h ∈ tests d xs :=
    List.mem_flatMap.mpr ⟨b,by rwa [short],List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩⟩
  obtain ⟨j,eq⟩ := force (d b i).isLt (all _ m')
  exact ⟨j,Fin.ext eq.symm⟩

theorem contextual (pos : 0 < h) :
    Refines L M q h ↔ ∀ (B : Type) (C : List (A ⊕ B) → Prop),
      Joint L C q h → Joint M C q h := by
  refine ⟨fun ok _ => substitute L M ok,fun replace => ?_⟩
  apply Classical.byContradiction
  intro no
  obtain ⟨us,_,_,yes,deny⟩ := distinguish L M pos no
  exact deny (replace Nat _ yes)

end Koto.ServiceContext
