import Proof.Parallax

/-! A pool for one-shot requests. Independent final obligations may be
satisfied in any order. Allocation does not anticipate their order. -/
namespace Koto.Halyard

abbrev Cut (E : Type) := E → Prop
abbrev Guard (E : Type) := Cut E → E → Prop
variable {E Q : Type}

def Sub (u v : Cut E) := ∀ x, u x → v x
def put (u : Cut E) (x : E) : Cut E := fun y => y = x ∨ u y
def Positive (g : Guard E) := ∀ u v, Sub u v → ∀ e, g u e → g v e

inductive Reach (g : Guard E) : Cut E → Prop
  | start : Reach g (fun _ => False)
  | fire {u e} (prev : Reach g u) (fresh : ¬u e) (ok : g u e) : Reach g (put u e)

variable {g : Guard E} {u v : Cut E}

theorem merge (pos : Positive g) (a : Reach g u) (b : Reach g v) :
    Reach g (fun x => u x ∨ v x) := by
  induction b with
  | start => simpa
  | @fire v e _ fresh ok ih =>
    by_cases old : u e
    · have eq : (fun x => u x ∨ put v e x) = (fun x => u x ∨ v x) := by
        funext x
        apply propext
        rcases Classical.em (x = e) with rfl | ne <;> simp [put, *]
      rw [eq]; exact ih
    have eq : (fun x => u x ∨ put v e x) = put (fun x => u x ∨ v x) e := by
      funext x
      exact propext or_left_comm
    rw [eq]
    exact .fire ih (fun h => fresh (h.resolve_left old)) (pos _ _ (fun _ => Or.inr) _ ok)

structure Loan (E Q : Type) where
  post : Q → E
  duty : Q → E → Prop

def Live (l : Loan E Q) (u : Cut E) (i : Q) :=
  u (l.post i) ∧ ∃ e, l.duty i e ∧ ¬ u e

def Together (g : Guard E) (l : Loan E Q) (qs : List Q) :=
  ∃ u, Reach g u ∧ ∀ i ∈ qs, Live l u i

/-- Pick a common forbidden set. Each post can now be checked in
isolation, even if the individual executions would overlap. -/
def Avoid (g : Guard E) (l : Loan E Q) (qs : List Q) :=
  ∃ ban : Cut E, (∀ i ∈ qs, ∃ e, l.duty i e ∧ ban e) ∧
    ∀ i ∈ qs, ∃ u, Reach g u ∧ u (l.post i) ∧ ∀ e, ban e → ¬u e

theorem joint (pos : Positive g) (l : Loan E Q) (qs : List Q) :
    Together g l qs ↔ Avoid g l qs := by
  constructor
  · rintro ⟨u,r,h⟩
    exact ⟨fun x => ¬ u x,fun i hi => (h i hi).2,
      fun i hi => ⟨u,r,(h i hi).1,fun _ => id⟩⟩
  rintro ⟨ban,debts,each⟩
  have aux : ∃ u, Reach g u ∧ (∀ e, ban e → ¬ u e) ∧ ∀ i ∈ qs, u (l.post i) := by
    clear debts
    induction qs with
    | nil => exact ⟨_,.start,fun _ _ => id,by simp⟩
    | cons i qs ih =>
      obtain ⟨u,r,post,skip⟩ := each i List.mem_cons_self
      obtain ⟨v,s,miss,rest⟩ := ih fun j m => each j (List.mem_cons_of_mem _ m)
      refine ⟨_,merge pos r s,fun e h m => (m.elim (skip e h) (miss e h)),fun j m => ?_⟩
      rcases List.mem_cons.mp m with rfl | mem
      · exact .inl post
      · exact .inr (rest j mem)
  obtain ⟨u,r,skip,posts⟩ := aux
  refine ⟨u,r,fun i m => ⟨posts i m,?_⟩⟩
  obtain ⟨e,d,h⟩ := debts i m
  exact ⟨e,d,skip e h⟩

def Fits (n : Nat) (live : Q → Prop) :=
  ∀ qs : List Q, qs.Nodup → (∀ i ∈ qs, live i) → qs.length ≤ n

theorem capacity (pos : Positive g) (l : Loan E Q) (n : Nat) :
    (∀ u, Reach g u → Fits n (Live l u)) ↔
      ∀ qs, qs.Nodup → Avoid g l qs → qs.length ≤ n := by
  constructor
  · intro fit qs nd ok
    obtain ⟨u,r,h⟩ := (joint pos l qs).mpr ok
    exact fit u r qs nd h
  exact fun small u r qs nd h => small qs nd ((joint pos l qs).mp ⟨u,r,h⟩)

namespace Spectrum

/-- Any downward closed family on the names can occur, even with a
single duty per request. The construction works for all finite supports. -/
def Down (f : Cut Nat → Prop) := ∀ s t, Sub s t → f t → f s

abbrev Tag := Nat × Bool
def loan : Loan Tag Nat := ⟨fun i => (i,false),fun i e => e = (i,true)⟩
def pending (u : Cut Tag) (n : Nat) : Cut Nat := fun i => i < n ∧ ¬u (i,true)

def program (f : Cut Nat → Prop) : Guard Tag := fun u e =>
  if e.2 then True else f (pending u (e.1+1))

variable {f : Cut Nat → Prop}

theorem positive (d : Down f) : Positive (program f) := by
  rintro u v le ⟨i,k⟩
  cases k
  · exact d _ _ (fun j h => ⟨h.1,fun e => h.2 (le _ e)⟩)
  · exact id

theorem bounded (d : Down f) (base : f (fun _ => False)) {u : Cut Tag}
    (h : Reach (program f) u) : f (Live loan u) := by
  have inv : ∃ n, (∀ i, u (i,false) → i < n) ∧ f (pending u n) := by
    induction h with
    | start => exact ⟨0,by simp,by unfold pending; simpa using base⟩
    | @fire u e _ _ ok ih =>
      obtain ⟨i,b⟩ := e
      obtain ⟨n,hi,hf⟩ := ih
      have old (m : Nat) (h : f (pending u m)) : f (pending (put u (i,b)) m) :=
        d _ _ (fun j k => ⟨k.1,fun e => k.2 (.inr e)⟩) h
      cases b
      · have bound (m : Nat) (a : n ≤ m) (c : i < m) :
            ∀ j, put u (i,false) (j,false) → j < m := by
          rintro j (eq|h)
          · exact (show j = i from congrArg Prod.fst eq).symm ▸ c
          · exact Nat.lt_of_lt_of_le (hi j h) a
        by_cases lt : i < n
        · exact ⟨n,bound n (Nat.le_refl _) lt,old _ hf⟩
        exact ⟨i+1,bound _ (by omega) (by omega),old _ ok⟩
      · exact ⟨n,fun j h => hi _ (h.resolve_left (by simp)),old _ hf⟩
  obtain ⟨n,hi,hf⟩ := inv
  apply d _ _ _ hf
  rintro i ⟨h,e,m,no⟩
  exact ⟨hi _ h,show ¬ u (i,true) from (show e = (i,true) from m) ▸ no⟩

/-- An unneeded duty can be waived in advance. In the witnessing
run waived requests are never posted. -/
theorem realize (d : Down f) {s : Cut Nat} (ok : f s) (n : Nat) :
    ∃ u, Reach (program f) u ∧ (∀ i, u (i,false) ↔ i < n ∧ s i) ∧
      ∀ i, u (i,true) ↔ i < n ∧ ¬ s i := by
  induction n with
  | zero => exact ⟨_,.start,by simp,by simp⟩
  | succ n ih =>
    obtain ⟨u,r,p,q⟩ := ih
    by_cases yes : s n
    · have ready : f (pending u (n+1)) := by
        apply d _ _ _ ok
        rintro i ⟨lt,no⟩
        by_cases eq : i = n
        · exact eq.symm ▸ yes
        exact Classical.byContradiction fun h => no ((q i).mpr ⟨by omega,h⟩)
      have t : Reach (program f) (put u (n,false)) := .fire r (by simp [p]) ready
      refine ⟨_,t,fun i => ?_,fun i => ?_⟩
      · by_cases eq : i = n
        · simp [put,eq,yes]
        simp [put,p,eq,show i < n+1 ↔ i < n by omega]
      · by_cases eq : i = n
        · simp [put,eq,q,yes]
        simp [put,q,show i < n+1 ↔ i < n by omega]
    · have t : Reach (program f) (put u (n,true)) := .fire r (by simp [q]) trivial
      refine ⟨_,t,fun i => ?_,fun i => ?_⟩
      · by_cases eq : i = n
        · simp [put,eq,p,yes]
        simp [put,p,show i < n+1 ↔ i < n by omega]
      · by_cases eq : i = n
        · simp [put,eq,yes]
        simp [put,q,eq,show i < n+1 ↔ i < n by omega]

theorem arbitrary (d : Down f) (base : f (fun _ => False)) (qs : List Nat) :
    Together (program f) loan qs ↔ f (fun i => i ∈ qs) := by
  constructor
  · rintro ⟨u,r,h⟩
    exact d _ _ (fun i m => h i m) (bounded d base r)
  intro h
  have bound : ∃ n, ∀ i ∈ qs, i < n := by
    clear h
    induction qs with
    | nil => exact ⟨0,by simp⟩
    | cons i qs ih =>
      obtain ⟨n,lt⟩ := ih
      exact ⟨i+n+1,fun j m => (List.mem_cons.mp m).elim
        (fun eq => by omega) (fun k => by have := lt j k; omega)⟩
  obtain ⟨n,lt⟩ := bound
  obtain ⟨u,r,p,q⟩ := realize d h n
  exact ⟨u,r,fun i m => ⟨(p i).mpr ⟨lt _ m,m⟩,(i,true),rfl,fun t => ((q _).mp t).2 m⟩⟩

/-- A second model forbids waivers. Every terminal event now has
a strictly earlier post. -/
def strict (f : Cut Nat → Prop) : Guard Tag :=
  fun u e => if e.2 then u (e.1,false) else f (pending u (e.1+1))

theorem strictPositive (d : Down f) : Positive (strict f) := by
  rintro u v le ⟨i,k⟩
  cases k
  · exact d _ _ (fun j h => ⟨h.1,fun e => h.2 (le _ e)⟩)
  · exact le _

theorem forget {u : Cut Tag} (h : Reach (strict f) u) : Reach (program f) u := by
  induction h with
  | start => exact .start
  | @fire _ e _ fresh ok ih =>
    apply Reach.fire ih fresh
    obtain ⟨_,b⟩ := e
    cases b
    · exact ok
    · trivial

/-- A target subset s can be kept open while scanning through n
names if each temporary insertion at the frontier is permitted. -/
theorem sweep (s : Cut Nat) (n : Nat)
    (fit : ∀ i, i < n → f (fun j => j = i ∨ j < i ∧ s j)) :
    ∃ u, Reach (strict f) u ∧ (∀ i, u (i,false) ↔ i < n) ∧
      ∀ i, u (i,true) ↔ i < n ∧ ¬ s i := by
  induction n with
  | zero => exact ⟨_,.start,by simp,by simp⟩
  | succ n ih =>
    obtain ⟨u,r,p,q⟩ := ih fun i h => fit i (by omega)
    have eq : pending u (n+1) = (fun j => j = n ∨ j < n ∧ s j) := by
      funext j
      rcases Nat.lt_trichotomy j n with lt | same | gt
      · simp [pending,q,lt,Nat.ne_of_lt lt,Nat.lt_succ_of_lt lt]
      · simp [pending,same,q]
      · simp [pending,Nat.ne_of_gt gt,Nat.not_lt_of_ge (Nat.le_of_lt gt),Nat.not_lt_of_ge gt]
    have ready : f (pending u (n+1)) := eq.symm ▸ fit n (by omega)
    have t : Reach (strict f) (put u (n,false)) := .fire r (by simp [p]) ready
    have bound (i : Nat) : put u (n,false) (i,false) ↔ i < n+1 := by
      simp [put,p]; omega
    by_cases yes : s n
    · refine ⟨_,t,bound,fun i => ?_⟩
      by_cases same : i = n
      · simp [put,same,q,yes]
      simp [put,q,show i < n+1 ↔ i < n by omega]
    · have t' : Reach (strict f) (put (put u (n,false)) (n,true)) :=
        .fire t (by simp [put,q]) (show put u (n,false) (n,false) from .inl rfl)
      refine ⟨_,t',fun i => ?_,fun i => ?_⟩
      · simp [put,p]; omega
      by_cases same : i = n
      · simp [put,same,yes]
      simp [put,q,same,show i < n+1 ↔ i < n by omega]

def Two (s : Cut Nat) := ∃ i j, ∀ x, s x → x = i ∨ x = j

theorem pairs (a b : Nat) : Together (strict Two) loan [a,b] := by
  have aux (i j : Nat) (le : i ≤ j) :
      ∃ u, Reach (strict Two) u ∧ Live loan u i ∧ Live loan u j := by
    let s := fun x => x = i ∨ x = j
    have fit (k : Nat) (lt : k < j+1) : Two (fun x => x = k ∨ x < k ∧ s x) := by
      refine ⟨k,i,fun x h => h.imp_right ?_⟩
      rintro ⟨l,eq | eq⟩
      · exact eq
      · omega
    obtain ⟨u,r,p,q⟩ := sweep s (j+1) fit
    have live (x : Nat) (h : s x) : Live loan u x :=
      ⟨(p x).mpr (by unfold s at h; omega),(x,true),rfl,fun t => ((q _).mp t).2 h⟩
    exact ⟨u,r,live i (.inl rfl),live j (.inr rfl)⟩
  rcases Nat.le_total a b with h | h
  · obtain ⟨u,r,l,k⟩ := aux a b h
    exact ⟨u,r,by simp [l,k]⟩
  obtain ⟨u,r,l,k⟩ := aux b a h
  exact ⟨u,r,by simp [l,k]⟩

theorem twoSlots {u : Cut Tag} (h : Reach (strict Two) u) : Fits 2 (Live loan u) := by
  have d : Down Two := fun _ _ sub ⟨i,j,k⟩ => ⟨i,j,fun x m => k x (sub x m)⟩
  obtain ⟨i,j,k⟩ := bounded d ⟨0,0,by simp⟩ (forget h)
  intro qs nd all
  exact nd.length_le_of_subset (l₂:=[i,j]) (fun x m => by simpa using k x (all x m))

/-- An arbitrary number of names need pairwise distinct static
slots even though no execution has more than two live loans. -/
theorem fixed {A : Type} (assign : Nat → A)
    (ok : ∀ u, Reach (strict Two) u → ∀ i j, Live loan u i → Live loan u j →
      assign i = assign j → i = j) : Function.Injective assign := by
  intro i j
  obtain ⟨u,r,h⟩ := pairs i j
  exact ok u r i j (h _ (by simp)) (h _ (by simp))

end Spectrum

namespace Word

variable {n : Nat} {live : Cut Q}

structure Pool (Q : Type) (n : Nat) where
  free : BitVec n
  slot : Q → Fin n

variable {p : Pool Q n}

def Valid (live : Cut Q) (p : Pool Q n) :=
  (∀ i j, live i → live j → p.slot i = p.slot j → i = j) ∧
  ∀ s : Fin n, p.free[s.val] = false ↔ ∃ i, live i ∧ p.slot i = s

theorem necessary (h : Valid live p) : Fits n live := by
  intro xs nd all
  have ok : (xs.map p.slot).Nodup := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      obtain ⟨miss,nd⟩ := List.nodup_cons.mp nd
      refine List.nodup_cons.mpr ⟨?_,ih nd (fun _ m => all _ (List.mem_cons_of_mem _ m))⟩
      intro mem
      obtain ⟨j,m,e⟩ := List.mem_map.mp mem
      have eq := h.1 j x (all j (List.mem_cons_of_mem _ m)) (all _ List.mem_cons_self) e
      exact miss (eq ▸ m)
  have le := ok.length_le_of_subset (l₂:=List.finRange n) (by simp [List.subset_def])
  simpa using le

/-- Even an arbitrary valid inherited assignment has a free register
if the next active set fits. No repacking of live slots is needed. -/
theorem room (h : Valid live p) {i : Q} (fresh : ¬live i)
    (fit : Fits n (put live i)) : p.free ≠ 0#n := by
  intro z
  have filled (s : Fin n) : ∃ j, live j ∧ p.slot j = s :=
    (h.2 s).mp (by simp [z])
  let atSlot := fun s => (filled s).choose
  have back (s : Fin n) : p.slot (atSlot s) = s := (filled s).choose_spec.2
  have use (s : Fin n) : live (atSlot s) := (filled s).choose_spec.1
  have nd : (i::(List.finRange n).map atSlot).Nodup := by
    apply List.nodup_cons.mpr
    constructor
    · intro m
      obtain ⟨s,_,eq⟩ := List.mem_map.mp m
      exact fresh (eq ▸ use s)
    · apply (List.nodup_finRange n).map
      intro a b ne e
      exact ne (by rw [← back a,← back b,e])
  have all (x : Q) (m : x ∈ i::(List.finRange n).map atSlot) : put live i x := by
    rcases List.mem_cons.mp m with rfl|m
    · exact .inl rfl
    obtain ⟨s,_,rfl⟩ := List.mem_map.mp m
    exact .inr (use s)
  have lt := fit _ nd all
  simp at lt
  omega

def pick (v : BitVec n) (h : v ≠ 0#n) : Fin n :=
  ⟨v.ctz.toNat,by
    have t := BitVec.getLsbD_true_ctz_of_ne_zero h
    exact Nat.lt_of_not_ge fun e => by simp [BitVec.getLsbD_of_ge v _ e] at t⟩

def clear (v : BitVec n) (s : Fin n) := v &&& ~~~(BitVec.twoPow n s.val)
def give (v : BitVec n) (s : Fin n) := v ||| BitVec.twoPow n s.val

def take [DecidableEq Q] (p : Pool Q n) (i : Q) (z : p.free ≠ 0#n) : Pool Q n :=
  let s := pick p.free z
  ⟨clear p.free s,fun j => if j = i then s else p.slot j⟩

def drop (p : Pool Q n) (i : Q) : Pool Q n :=
  ⟨give p.free (p.slot i),p.slot⟩

theorem acquire [DecidableEq Q] (h : Valid live p) {i : Q} (fresh : ¬live i)
    (z : p.free ≠ 0#n) : Valid (put live i) (take p i z) := by
  let s := pick p.free z
  have bit : p.free[s.val] = true := BitVec.getLsbD_true_ctz_of_ne_zero z
  have vacant (j : Q) (l : live j) : p.slot j ≠ s :=
    fun eq => Bool.noConfusion (bit.symm.trans ((h.2 _).mpr ⟨j,l,eq⟩))
  have old (j : Q) (l : live j) : (take p i z).slot j = p.slot j := by
    have ne : j ≠ i := fun eq => fresh (eq ▸ l)
    simp [take,ne]
  have new : (take p i z).slot i = s := by simp [take,s]
  constructor
  · rintro a b (rfl|a') (rfl|b') eq
    · rfl
    · rw [new,old _ b'] at eq
      exact (vacant _ b' eq.symm).elim
    · rw [new,old _ a'] at eq
      exact (vacant _ a' eq).elim
    · rw [old _ a',old _ b'] at eq
      exact h.1 _ _ a' b' eq
  · intro t
    change (clear p.free s)[t.val] = false ↔ _
    by_cases eq : t = s
    · subst t
      exact ⟨fun _ => ⟨_,.inl rfl,new⟩,fun _ => by simp [clear]⟩
    have mask : (BitVec.twoPow n s.val)[t.val] = false := by
      simp [BitVec.getElem_twoPow,mt Fin.ext eq]
    rw [clear,BitVec.getElem_and,BitVec.getElem_not,mask]
    simp only [Bool.not_false,Bool.and_true,h.2]
    constructor
    · rintro ⟨j,l,e⟩
      exact ⟨j,.inr l,(old j l).trans e⟩
    · rintro ⟨j,rfl|l,e⟩
      · exact (eq (e.symm.trans new)).elim
      exact ⟨j,l,(old j l).symm.trans e⟩

theorem release (h : Valid live p) {i : Q} (yes : live i) :
    Valid (fun j => live j ∧ j ≠ i) (drop p i) := by
  refine ⟨fun a b ha hb => h.1 _ _ ha.1 hb.1,fun t => ?_⟩
  change (give p.free (p.slot i))[t.val] = false ↔ ∃ j, (live j ∧ j ≠ i) ∧ p.slot j = t
  by_cases eq : t = p.slot i
  · subst t
    constructor
    · simp [give]
    rintro ⟨j,⟨l,ne⟩,e⟩
    exact (ne (h.1 _ _ l yes e)).elim
  have mask : (BitVec.twoPow n (p.slot i).val)[t.val] = false := by
    simp [BitVec.getElem_twoPow,mt Fin.ext eq]
  rw [give,BitVec.getElem_or,mask,Bool.or_false,h.2]
  exact ⟨fun ⟨j,l,e⟩ => ⟨j,⟨l,fun same => eq (same ▸ e.symm)⟩,e⟩,
    fun ⟨j,l,e⟩ => ⟨j,l.1,e⟩⟩

/-- The order of the physical attempts is chosen by the environment.
Releasing a ticket is an input justified by the loan contract. -/
inductive Event (Q : Type)
  | post (key : Q)
  | retire (key : Q)

def fee : Event Q → Nat
  | .post _ => 6
  | .retire _ => 3

def direct (xs : List (Event Q)) := (xs.map fee).sum

inductive Trace (n : Nat) : Cut Q → List (Event Q) → Cut Q → Prop
  | done (u : Cut Q) : Trace n u [] u
  | post {i u xs t} (fresh : ¬u i) (bound : Fits n (put u i))
      (next : Trace n (put u i) xs t) : Trace n u (.post i :: xs) t
  | retire {i u xs t} (active : u i)
      (next : Trace n (fun j => u j ∧ j ≠ i) xs t) : Trace n u (.retire i :: xs) t

variable [DecidableEq Q]

/-- One zero test, CTZ, one shift, complement, AND and table write
on successful admission. Table read, shift and OR on retirement. -/
def execute (p : Pool Q n) : List (Event Q) → Option (Pool Q n × Nat)
  | [] => some (p,0)
  | .post i :: xs =>
    if z : p.free = 0#n then none else
      (execute (take p i z) xs).map fun (p,c) => (p,6+c)
  | .retire i :: xs =>
    (execute (drop p i) xs).map fun (p,c) => (p,3+c)

theorem specialize {xs : List (Event Q)} {t : Cut Q} (tr : Trace n live xs t)
    (h : Valid live p) :
    ∃ q, execute p xs = some (q,direct xs) ∧ Valid t q := by
  induction tr generalizing p with
  | done => exact ⟨p,rfl,h⟩
  | @post i u xs t fresh bound _ ih =>
    have z := room h fresh bound
    obtain ⟨q,e,k⟩ := ih (acquire h fresh z)
    refine ⟨q,?_,k⟩
    rw [execute,dite_eq_right z,e]
    simp [direct,fee]
  | retire active _ ih =>
    obtain ⟨q,e,k⟩ := ih (release h active)
    exact ⟨q,by simp [execute,e,direct,fee],k⟩

/-- An unrelated live address survives every step, including
arbitrarily many intervening reuses of the other addresses. -/
theorem pinned {xs : List (Event Q)} {t : Cut Q} (tr : Trace n live xs t)
    (h : Valid live p) (i : Q) (active : live i) (hold : Event.retire i ∉ xs)
    {q : Pool Q n} {cost : Nat} (e : execute p xs = some (q,cost)) :
    t i ∧ q.slot i = p.slot i := by
  induction tr generalizing p cost with
  | done =>
    simp [execute] at e
    exact ⟨active,congrArg (fun a => a.slot i) e.1.symm⟩
  | @post j u xs t fresh bound _ ih =>
    have z := room h fresh bound
    have ne : i ≠ j := fun eq => fresh (eq ▸ active)
    rw [execute,dite_eq_right z,Option.map_eq_some_iff] at e
    obtain ⟨⟨p',k⟩,eq,d⟩ := e
    simp only [Prod.mk.injEq] at d
    obtain ⟨alive,place⟩ := ih (p := take p j z) (cost := k) (acquire h fresh z) (.inr active)
      (fun m => hold (List.mem_cons_of_mem _ m)) (by rw [← d.1]; exact eq)
    exact ⟨alive,by simpa [take,ne] using place⟩
  | @retire j u xs t yes _ ih =>
    rw [execute,Option.map_eq_some_iff] at e
    obtain ⟨⟨p',k⟩,eq,d⟩ := e
    simp only [Prod.mk.injEq] at d
    have ne : i ≠ j := fun e => hold (List.mem_cons.mpr (.inl (e ▸ rfl)))
    exact ih (p := drop p j) (cost := k) (release h yes) ⟨active,ne⟩ (fun m => hold (List.mem_cons_of_mem _ m))
      (by rw [← d.1]; exact eq)

end Word

end Koto.Halyard
