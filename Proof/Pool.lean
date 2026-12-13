import Std

/-! Check the progress available under a shared queue budget. A cut forgets
    values. A row records what a host can still do from that cut. -/
namespace Koto.Role.Pool

structure Cut where
  phase : List Nat
  depth : List ((Nat × Nat) × Nat)
  deriving DecidableEq

variable {n : Nat}
abbrev Delta (n : Nat) := Cut → Fin n → Option Cut

def walk (f : Delta n) (s : Cut) : List (Fin n) → Option Cut
  | [] => some s
  | i :: more => (f s i).bind fun u => walk f u more

def Can (f : Delta n) (s : Cut) (k : Nat) : Prop :=
  ∃ xs : List (Fin n), xs.length = k ∧ (walk f s xs).isSome = true

theorem can_succ (f : Delta n) (s : Cut) (k : Nat) :
    Can f s (k+1) ↔ ∃ i u, f s i = some u ∧ Can f u k := by
  constructor
  · rintro ⟨_ | ⟨i,xs⟩,len,h⟩
    · contradiction
    rw [walk] at h
    cases e : f s i with
    | none => simp [e] at h
    | some u => exact ⟨i,u,e,xs,Nat.succ.inj len,by simpa [e] using h⟩
  · rintro ⟨i,u,e,xs,len,h⟩
    exact ⟨i :: xs,by simp [len],by simp [walk,e,h]⟩

structure Row (n : Nat) where
  cut : Cut
  remaining : Option Nat
  moves : List (Option (Nat × Bool))

abbrev Table (n : Nat) := List (Row n)

/-- Certificate lookup must agree with report order, even out of range. -/
structure Index (n : Nat) where
  rows : Table n
  get : Nat → Option (Row n)
  correct : get = fun i => rows[i]?

def Index.leaf (rows : Table n) : Index n :=
  ⟨rows, fun i => rows[i]?, rfl⟩

def Index.join (k : Nat) (l r : Index n) (size : l.rows.length = k) : Index n :=
  ⟨l.rows ++ r.rows, fun i => if i < k then l.get i else r.get (i-k), by
    funext i
    simp only [List.getElem?_append, l.correct, r.correct, size]⟩

def edge (r : Row n) (i : Fin n) := r.moves[i.val]?.join
def dest (get : Nat → Option (Row n)) (r : Row n) (i : Fin n) :=
  (edge r i).bind fun m => get m.1
def grant (r : Row n) (i : Fin n) := ((edge r i).map Prod.snd).getD false

/-- An unbounded rank admits every finite horizon. -/
def admits (a : Option Nat) (k : Nat) : Prop := ∀ x, a = some x → k ≤ x

def within : Option Nat → Option Nat → Bool
  | none, _ => true
  | some _, none => false
  | some x, some y => decide (y < x)

/-- All moves are checked, including the ones outside the discovery tree. -/
abbrev Correct (f : Delta n) (get : Nat → Option (Row n)) (r : Row n) :=
  (r.remaining ≠ some 0 ↔ ∃ i, grant r i = true) ∧
  ∀ i, f r.cut i = (dest get r i).map Row.cut ∧
    (edge r i).isSome = (dest get r i).isSome ∧
    (dest get r i).all (fun y => within r.remaining y.remaining) = true ∧
    grant r i = (dest get r i).any (fun y => decide (r.remaining = y.remaining.map Nat.succ))

def Reached (f : Delta n) (root s : Cut) := ∃ xs, walk f root xs = some s

def Valid (f : Delta n) (root : Cut) (t : Table n) :=
  (∃ r ∈ t, r.cut = root) ∧ ∀ r ∈ t, Reached f root r.cut ∧ Correct f (fun j => t[j]?) r

/-- Entry k names the parent and actor that discovered row k+1. The edge
    may be suboptimal. Its destination and decreasing parent index matter. -/
def spans (get : Nat → Option (Row n)) (count : Nat) (parents : List (Nat × Fin n)) : Bool :=
  count == parents.length + 1 && parents.zipIdx.all fun ((p,i),k) =>
    p ≤ k && (get p).any fun r => (edge r i).any (fun e => e.1 == k+1)

variable {f : Delta n} {root : Cut} {t : Table n} {r : Row n} {i : Fin n} {u : Cut}

private theorem Reached.step {s : Cut} (h : Reached f root s) (e : f s i = some u) :
    Reached f root u := by
  obtain ⟨xs,path⟩ := h
  refine ⟨xs ++ [i],?_⟩
  induction xs generalizing root with
  | nil => cases Option.some.inj path; simp [walk,e]
  | cons j xs ih =>
    obtain ⟨v,first,tail⟩ := Option.bind_eq_some_iff.mp path
    simp [walk,first,ih tail]

/-- Reconstruct all histories by induction on discovery order. A cycle
    disconnected from the root cannot justify its own reachability. -/
theorem certify (idx : Index n) {parents : List (Nat × Fin n)}
    (start : idx.rows.head?.map Row.cut = some root)
    (tree : spans idx.get idx.rows.length parents = true)
    (rows : ∀ a ∈ idx.rows, Correct f idx.get a) : Valid f root idx.rows := by
  rcases idx with ⟨t,_,rfl⟩
  dsimp only at start tree rows ⊢
  rw [List.head?_eq_getElem?] at start
  obtain ⟨first,atFirst,eq⟩ := Option.map_eq_some_iff.mp start
  refine ⟨⟨first,List.mem_of_getElem? atFirst,eq⟩,fun a mem => ⟨?_,rows a mem⟩⟩
  obtain ⟨k,atRow⟩ := List.mem_iff_getElem?.mp mem
  obtain ⟨size,links⟩ := Bool.and_eq_true_iff.mp tree
  have len := eq_of_beq size
  clear mem
  induction k using Nat.strongRecOn generalizing a with
  | ind k ih =>
    cases k with
    | zero =>
      cases Option.some.inj (atFirst.symm.trans atRow)
      exact ⟨[],congrArg some eq.symm⟩
    | succ k =>
      have lt := (List.getElem?_eq_some_iff.mp atRow).choose
      obtain ⟨p,j,atLink⟩ : ∃ p j, parents[k]? = some (p,j) := by
        exact ⟨_,_,List.getElem?_eq_getElem (by omega)⟩
      have link := List.all_eq_true.mp links ((p,j),k) (List.mem_zipIdx_iff_getElem?.mpr atLink)
      simp only [Bool.and_eq_true,decide_eq_true_eq,Option.any_eq_true,beq_iff_eq] at link
      obtain ⟨le,b,atParent,⟨idx,bit⟩,op,rfl⟩ := link
      have h := ih p (by omega) b atParent
      apply h.step (i := j)
      rw [(rows b (List.mem_of_getElem? atParent)).2 j |>.1]
      simp [dest,op,atRow]

private theorem destination (h : Valid f root t) (mem : r ∈ t) (e : f r.cut i = some u) :
    ∃ y ∈ t, y.cut = u ∧ within r.remaining y.remaining = true ∧
      (grant r i = true ↔ r.remaining = y.remaining.map Nat.succ) := by
  obtain ⟨step,_,bound,g⟩ := (h.2 r mem).2.2 i
  obtain ⟨y,d,eq⟩ := Option.map_eq_some_iff.mp (step.symm.trans e)
  obtain ⟨_,_,idx⟩ := Option.bind_eq_some_iff.mp d
  exact ⟨y,List.mem_of_getElem? idx,eq,by simpa [d] using bound,by simp [g,d]⟩

theorem reachable_iff (h : Valid f root t) (s : Cut) :
    (∃ xs, walk f root xs = some s) ↔ ∃ r ∈ t, r.cut = s := by
  constructor
  · rintro ⟨xs,path⟩
    obtain ⟨a,mem,eq⟩ := h.1
    rw [← eq] at path
    clear eq
    induction xs generalizing a with
    | nil => exact ⟨a,mem,Option.some.inj path⟩
    | cons j xs ih =>
      obtain ⟨v,e,tail⟩ := Option.bind_eq_some_iff.mp path
      obtain ⟨y,my,rfl,_,_⟩ := destination h mem e
      exact ih y tail my
  · rintro ⟨a,mem,rfl⟩
    exact (h.2 a mem).1

private theorem forward {a b : Option Nat} {k : Nat}
    (w : within a b = true) (ok : admits b k) : admits a (k+1) := by
  cases a <;> cases b <;> simp [within,admits] at * <;> omega

private theorem backward {a b : Option Nat} {k : Nat}
    (g : a = b.map Nat.succ) (ok : admits a (k+1)) : admits b k := by
  cases b <;> simp [admits,g] at * <;> assumption

theorem horizon_iff (h : Valid f root t) (mem : r ∈ t) (k : Nat) :
    Can f r.cut k ↔ admits r.remaining k := by
  induction k generalizing r with
  | zero => exact ⟨fun _ _ _ => Nat.zero_le _,fun _ => ⟨[],rfl,rfl⟩⟩
  | succ k ih =>
    rw [can_succ]
    constructor
    · rintro ⟨j,v,e,ok⟩
      obtain ⟨y,my,rfl,bound,_⟩ := destination h mem e
      exact forward bound ((ih my).mp ok)
    · intro ok
      obtain ⟨j,g⟩ := (h.2 r mem).2.1.mp (fun z => Nat.not_succ_le_zero k (ok 0 z))
      obtain ⟨step,_,_,eq⟩ := (h.2 r mem).2.2 j
      cases d : dest (fun i => t[i]?) r j with
      | none => simp [d,g] at eq
      | some y =>
        obtain ⟨_,_,idx⟩ := Option.bind_eq_some_iff.mp d
        exact ⟨j,y.cut,by simp [step,d],(ih (List.mem_of_getElem? idx)).mpr
          (backward (by simpa [d,g] using eq.symm) ok)⟩

/-- A granted commitment preserves every achievable horizon, even at a cut
    with arbitrarily long continuations. -/
theorem grant_iff (h : Valid f root t) (mem : r ∈ t) (e : f r.cut i = some u) :
    grant r i = true ↔ ∀ k, Can f r.cut (k+1) → Can f u k := by
  obtain ⟨y,my,rfl,bound,g⟩ := destination h mem e
  simp only [g,horizon_iff h mem,horizon_iff h my]
  refine ⟨fun eq _ => backward eq,?_⟩
  generalize r.remaining = a, y.remaining = b at *
  cases a <;> cases b <;> simp [within,admits] at *
  · rename_i k
    exact ⟨k+1,Nat.lt_succ_self k⟩
  · rename_i x y
    intro hs
    have := hs (x-1) (by omega)
    omega

abbrev Key (n : Nat) := Fin n × Nat × Nat
abbrev View (n : Nat) := Cut → Fin n → Nat
abbrev Policy (n : Nat) := Fin n → Nat → Nat → Bool
variable {view : View n}
def phase (s : Cut) (i : Fin n) := s.phase[i.val]?.getD 0
def permit (bad : List (Key n)) : Policy n := fun i j d => decide ((i,j,d) ∉ bad)

abbrev Safe (rows : Table n) (view : View n) (p : Policy n) :=
  ∀ a ∈ rows, ∀ j, (edge a j).isSome = true → p j (phase a.cut j) (view a.cut j) = true → grant a j = true

abbrev Covered (r : Row n) (view : View n) (p : Policy n) :=
  ∃ j, (edge r j).isSome = true ∧ p j (phase r.cut j) (view r.cut j) = true

abbrev Total (rows : Table n) (view : View n) (p : Policy n) :=
  ∀ a ∈ rows, a.remaining ≠ some 0 → Covered a view p

/-- A permission only matters on enabled moves. Check safety and coverage
    together, skipping the policy lookup for safety on an optimal edge. -/
def checkPolicy (rows : Table n) (view : View n) (p : Policy n) : Bool :=
  rows.all fun a =>
    let allowed := fun j => (edge a j).isSome && p j (phase a.cut j) (view a.cut j)
    (List.finRange n).all (fun j => grant a j || !(allowed j)) &&
    (a.remaining == some 0 || (List.finRange n).any allowed)

theorem checkPolicy_iff {p : Policy n} :
    checkPolicy t view p = true ↔ Safe t view p ∧ Total t view p := by
  simp only [checkPolicy,List.all_eq_true,List.any_eq_true,List.mem_finRange,
    true_implies,true_and,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq]
  constructor
  · intro ok
    constructor
    · intro a m j enabled yes
      simpa [enabled,yes] using (ok a m).1 j
    · exact fun a m live => (ok a m).2.resolve_left live
  · rintro ⟨safe,total⟩ a m
    constructor
    · intro j
      by_cases hit : (edge a j).isSome = true ∧ p j (phase a.cut j) (view a.cut j) = true
      · exact .inl (safe a m j hit.1 hit.2)
      · exact .inr (by simpa only [← Bool.and_eq_true, Bool.not_eq_true, Bool.not_eq_true'] using hit)
    · by_cases stop : a.remaining = some 0
      · exact .inl stop
      · exact .inr (total a m stop)

abbrev Loses (view : View n) (key : Key n) (a : Row n) :=
  phase a.cut key.1 = key.2.1 ∧ view a.cut key.1 = key.2.2 ∧
    (edge a key.1).isSome = true ∧ grant a key.1 = false

abbrev Justified (rows : Table n) (view : View n) (bad : List (Key n)) :=
  ∀ key ∈ bad, ∃ a ∈ rows, Loses view key a

/-- One address per withheld key suffices. The index ties each counterexample
    to the same rows whose reachability is proved by `certify`. -/
theorem Index.justified (idx : Index n) (reasons : List (Nat × Key n))
    (ok : ∀ e ∈ reasons, (idx.get e.1).any (fun a => decide (Loses view e.2 a)) = true) :
    Justified idx.rows view (reasons.map Prod.snd) := by
  intro key mem
  obtain ⟨e,me,rfl⟩ := List.mem_map.mp mem
  obtain ⟨a,atRow,loss⟩ := (Option.any_eq_true _ _).mp (ok e me)
  rw [idx.correct] at atRow
  exact ⟨a,List.mem_of_getElem? atRow,of_decide_eq_true loss⟩

/-- Postprocessing a report can merge losing keys. Every resulting key
    still has a losing occurrence at the very same cut. -/
theorem Justified.map {bad : List (Key n)} {small large : View n}
    (h : Justified t large bad) (transform : Nat → Nat)
    (eq : ∀ s i, small s i = transform (large s i)) :
    Justified t small (bad.map fun k => (k.1,k.2.1,transform k.2.2)) := by
  intro key mem
  obtain ⟨k,m,rfl⟩ := List.mem_map.mp mem
  obtain ⟨a,ma,ph,seen,on,no⟩ := h k m
  exact ⟨a,ma,ph,(eq a.cut k.1).trans (congrArg transform seen),on,no⟩

theorem greatest {bad : List (Key n)} (why : Justified t view bad)
    {p : Policy n} (safe : Safe t view p) (j : Fin n) (k d : Nat) (yes : p j k d = true) :
    permit bad j k d = true := by
  apply decide_eq_true
  intro forbidden
  obtain ⟨a,mem,eq,see,on,no⟩ := why (j,k,d) forbidden
  have g := safe a mem j on (by rw [show phase a.cut j = k from eq, show view a.cut j = d from see]; exact yes)
  exact Bool.noConfusion (g.symm.trans no)

theorem local_iff {bad : List (Key n)} (why : Justified t view bad)
    (ok : Safe t view (permit bad)) :
    (∃ p, Safe t view p ∧ Total t view p) ↔ Total t view (permit bad) := by
  constructor
  · rintro ⟨p,safe,covers⟩ a mem openRow
    obtain ⟨j,on,yes⟩ := covers a mem openRow
    exact ⟨j,on,greatest why safe j _ _ yes⟩
  · exact fun covers => ⟨_,ok,covers⟩

/-- A policy may choose any enabled actor that it permits. It must leave
    at least one such choice whenever the original system could progress. -/
def Preserves (f : Delta n) (s : Cut) (view : View n) (p : Policy n) : Prop :=
  ∀ a, (∃ xs, walk f s xs = some a) →
    (∀ j b, f a j = some b → p j (phase a j) (view a j) = true →
      ∀ k, Can f a (k+1) → Can f b k) ∧
    (Can f a 1 → ∃ j, (f a j).isSome = true ∧ p j (phase a j) (view a j) = true)

theorem preserves_iff (h : Valid f root t) (p : Policy n) :
    Preserves f root view p ↔ Safe t view p ∧ Total t view p := by
  have enabled (a : Row n) (m : a ∈ t) (j : Fin n) :
      (f a.cut j).isSome = (edge a j).isSome := by
    obtain ⟨e,d,_⟩ := (h.2 a m).2.2 j
    simp [e,d]
  have nonterminal (a : Row n) (m : a ∈ t) : Can f a.cut 1 ↔ a.remaining ≠ some 0 := by
    rw [horizon_iff h m]
    cases a.remaining <;> simp [admits] <;> omega
  constructor
  · intro ok
    constructor
    · intro a m j on yes
      rw [← enabled a m] at on
      obtain ⟨b,e⟩ := Option.isSome_iff_exists.mp on
      exact (grant_iff h m e).mpr
        ((ok _ (h.2 a m).1).1 j b e yes)
    · intro a m live
      obtain ⟨j,on,yes⟩ := (ok _ (h.2 a m).1).2 ((nonterminal a m).mpr live)
      exact ⟨j,(enabled a m j).symm.trans on,yes⟩
  · rintro ⟨safe,total⟩ a path
    obtain ⟨r,m,rfl⟩ := (reachable_iff h a).mp path
    constructor
    · intro j b e yes
      exact (grant_iff h m e).mp (safe r m j (by rw [← enabled r m,e]; rfl) yes)
    · intro live
      obtain ⟨j,on,yes⟩ := total r m ((nonterminal r m).mp live)
      exact ⟨j,(enabled r m j).trans on,yes⟩

theorem policy_iff (h : Valid f root t) {bad : List (Key n)}
    (why : Justified t view bad) (ok : Safe t view (permit bad)) :
    (∃ p, Preserves f root view p) ↔ Total t view (permit bad) := by
  simp only [preserves_iff h,local_iff why ok]

/-- Ignore all other queues. At threshold zero only the actor's phase
    remains visible, at threshold one the actor can also test for emptiness. -/
def limit (v : View n) (b : Nat) : View n := fun s i => min b (v s i)

private theorem clip_eq {a b : Nat} (le : a ≤ b) (s : Cut) (i : Fin n) :
    limit view a s i = min a (limit view b s i) := by
  simp only [limit,← Nat.min_assoc,Nat.min_eq_left le]

theorem Justified.clip {bad : List (Key n)} {a b : Nat}
    (h : Justified t (limit view b) bad) (le : a ≤ b) :
    Justified t (limit view a) (bad.map fun k => (k.1,k.2.1,min a k.2.2)) :=
  h.map (min a) (clip_eq le)

def Possible (f : Delta n) (s : Cut) (v : View n) := ∃ p, Preserves f s v p

theorem obstruction (h : Valid f root t) {bad : List (Key n)}
    (why : Justified t view bad) (m : r ∈ t) (openRow : r.remaining ≠ some 0)
    (stuck : ¬ Covered r view (permit bad)) : ¬ Possible f root view := by
  rintro ⟨p,ok⟩
  obtain ⟨safe,total⟩ := (preserves_iff h p).mp ok
  obtain ⟨j,on,yes⟩ := total r m openRow
  exact stuck ⟨j,on,greatest why safe j _ _ yes⟩

theorem Possible.refine {small large : View n} (transform : Nat → Nat)
    (eq : ∀ s i, small s i = transform (large s i)) (h : Possible f root small) :
    Possible f root large := by
  obtain ⟨p,ok⟩ := h
  refine ⟨fun i j d => p i j (transform d),?_⟩
  simpa only [Preserves,eq] using ok

theorem Possible.mono {a b : Nat} (le : a ≤ b)
    (h : Possible f root (limit view a)) : Possible f root (limit view b) :=
  Possible.refine (min a) (clip_eq le) h

theorem minimum {a : Nat} (yes : Possible f root (limit view a))
    (no : a ≠ 0 → ¬ Possible f root (limit view (a-1))) (b : Nat) :
    Possible f root (limit view b) ↔ a ≤ b := by
  constructor
  · intro h
    exact Nat.le_of_not_gt (fun lt => no (by omega) (h.mono (by omega)))
  · intro le
    exact yes.mono le

theorem insufficient (no : ¬ Possible f root view) (b : Nat) :
    ¬ Possible f root (limit view b) := fun h =>
  no (Possible.refine (min b) (fun _ _ => rfl) h)

def restrict (f : Delta n) (view : View n) (p : Policy n) : Delta n :=
  fun a j => if p j (phase a j) (view a j) then f a j else none

theorem forget_policy {view : View n} {p : Policy n}
    {xs : List (Fin n)} {a b : Cut} (path : walk (restrict f view p) a xs = some b) :
    walk f a xs = some b := by
  induction xs generalizing a with
  | nil => exact path
  | cons j xs ih =>
    obtain ⟨v,e,tail⟩ := Option.bind_eq_some_iff.mp path
    simp only [restrict] at e
    split at e
    next => exact Option.bind_eq_some_iff.mpr ⟨_,e,ih tail⟩
    next => contradiction

/-- No denials means the entire admission test can disappear. At threshold
    zero a nonempty test is a function of the local phase alone. -/
theorem erase_policy (f : Delta n) (v : View n) :
    restrict f v (permit []) = f := by
  funext s i
  simp [restrict,permit]

theorem erase_depth (f : Delta n) (v : View n) (p : Policy n) :
    restrict f (limit v 0) p =
      fun s i => if p i (phase s i) 0 then f s i else none := by
  funext s i
  simp [restrict,limit]

/-- Every finite maximal run has the best attainable length. If every
    horizon was attainable, no compliant run can finish at a dead end. -/
theorem maximal {p : Policy n} (ok : Preserves f root view p)
    {a b : Cut} (reach : ∃ xs, walk f root xs = some a) {xs : List (Fin n)}
    (path : walk (restrict f view p) a xs = some b) (stop : ∀ j, restrict f view p b j = none) :
    ¬ Can f a (xs.length + 1) := by
  induction xs generalizing a with
  | nil =>
    cases Option.some.inj path
    intro more
    obtain ⟨j,on,yes⟩ := (ok b reach).2 more
    simp [(show f b j = none by simpa [restrict,yes] using stop j)] at on
  | cons j xs ih =>
    obtain ⟨v,take,run⟩ := Option.bind_eq_some_iff.mp path
    simp only [restrict] at take
    split at take
    next yes =>
      have reached := Reached.step (f := f) (root := root) reach take
      exact fun more => ih reached run ((ok a reach).1 j v take yes _ more)
    next => contradiction

end Koto.Role.Pool
