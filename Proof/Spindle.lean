import Proof.Core

/-! An opportunity names the only previous words the receiver may
inspect. A singleton captures a copy, a merge includes the old destination
explicitly, and an empty list forgets the overwritten word. -/
namespace Koto.Spindle
variable {S V W : Type} [DecidableEq S]

structure Move (S : Type) where
  dst : S
  inputs : List S

abbrev Bank (S : Type) := S → Nat

def put (m : Bank S) (d : S) (v : Nat) : Bank S := fun i => if i = d then v else m i

def gather (m : Bank S) : List S → Nat
  | [] => 0
  | i::is => m i ||| gather m is

def update (m : Bank S) (a : Move S) := put m a.dst (gather m a.inputs)
def run (m : Bank S) (p : List (Move S)) := p.foldl update m

def prior (a : Move S) (want : List S) :=
  if a.dst ∈ want then a.inputs ++ want.filter (fun i => decide (i ≠ a.dst)) else want

def need (p : List (Move S)) (want : List S) := p.foldr prior want

def slice : List (Move S) → List S → List (Move S)
  | [],_ => []
  | a::p,want =>
    if a.dst ∈ need p want then a :: slice p want else slice p want

theorem inputs (a : Move S) (want : List S) (i : S) :
    i ∈ prior a want ↔ (a.dst ∈ want ∧ i ∈ a.inputs) ∨ (i ∈ want ∧ i ≠ a.dst) := by
  unfold prior
  split <;> simp <;> grind

/-- No fixed encoding, cardinality, decoder or deterministic merge law is
assumed. At each step all information retained by the destination must
have been included in its input list. -/
def Allowed (a : Move S) (m n : W → S → V) :=
  (∀ x i, i ≠ a.dst → n x i = m x i) ∧
  ∀ x y, (∀ i ∈ a.inputs, m x i = m y i) → n x a.dst = n y a.dst

inductive Local : List (Move S) → (W → S → V) → (W → S → V) → Prop
  | nil (m) : Local [] m m
  | step {a p m b n} : Allowed a m b → Local p b n → Local (a::p) m n

theorem invisible {p : List (Move S)} {m n : W → S → V} (ok : Local p m n)
    (x y : W) (want : List S) (same : ∀ i ∈ need p want, m x i = m y i) :
    ∀ i ∈ want, n x i = n y i := by
  induction ok with
  | nil => exact same
  | @step a p m b n act _ ih =>
    apply ih
    intro i hi
    change ∀ j ∈ prior a (need p want), _ at same
    by_cases eq : i = a.dst
    · subst i
      exact act.2 _ _ fun j hj => same j ((inputs _ _ _).mpr (.inl ⟨hi,hj⟩))
    · rw [act.1 x i eq,act.1 y i eq]
      exact same i ((inputs _ _ _).mpr (.inr ⟨hi,eq⟩))

omit [DecidableEq S] in
theorem gathered (m : Bank S) (is : List S) (k : Nat) :
    (gather m is).testBit k = true ↔ ∃ i ∈ is, (m i).testBit k = true := by
  induction is with
  | nil => simp [gather]
  | cons i is ih => simp [gather,Nat.testBit_or,ih]

theorem step_bits (m : Bank S) (a : Move S) (want : List S) (k : Nat) :
    (∃ i ∈ want, (update m a i).testBit k = true) ↔
      ∃ i ∈ prior a want, (m i).testBit k = true := by
  constructor
  · rintro ⟨i,hi,h⟩
    by_cases eq : i = a.dst
    · subst i
      simp only [update,put,↓reduceIte,gathered] at h
      obtain ⟨j,hj,ok⟩ := h
      exact ⟨j,(inputs _ _ _).mpr (.inl ⟨hi,hj⟩),ok⟩
    · exact ⟨i,(inputs _ _ _).mpr (.inr ⟨hi,eq⟩),by simpa [update,put,eq] using h⟩
  · rintro ⟨i,hi,h⟩
    rcases (inputs _ _ _).mp hi with ⟨hd,ha⟩ | ⟨hw,ne⟩
    · exact ⟨a.dst,hd,by simpa [update,put] using (gathered m a.inputs k).mpr ⟨i,ha,h⟩⟩
    · exact ⟨i,hw,by simpa [update,put,ne] using h⟩

theorem transport (p : List (Move S)) (want : List S) (m : Bank S) (k : Nat) :
    (∃ i ∈ want, (run m p i).testBit k = true) ↔
      ∃ i ∈ need p want, (m i).testBit k = true := by
  induction p generalizing m with
  | nil => exact Iff.rfl
  | cons a p ih => exact (ih (update m a)).trans (step_bits m a (need p want) k)

theorem delivered (p : List (Move S)) (d : S) (m : Bank S) (k : Nat) :
    (run m p d).testBit k = true ↔ ∃ i ∈ need p [d], (m i).testBit k = true := by
  simpa using transport p [d] m k

omit [DecidableEq S] in
theorem same_gather (is : List S) {m n : Bank S} (same : ∀ i ∈ is, m i = n i) :
    gather m is = gather n is := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    simp only [List.forall_mem_cons] at same
    rw [gather,gather,same.1,ih same.2]

theorem local_run (p : List (Move S)) (m : W → Bank S) :
    Local p m (fun x => run (m x) p) := by
  induction p generalizing m with
  | nil => exact .nil _
  | cons a p ih =>
    refine .step (b := fun x => update (m x) a) ⟨?_,?_⟩ (ih _)
    · intro x i ne
      simp [update,put,ne]
    · intro x y eq
      simp [update,put,same_gather _ eq]

theorem sliced (p : List (Move S)) (want : List S) (m n : Bank S)
    (agree : ∀ i ∈ need p want, m i = n i) :
    ∀ i ∈ want, run m p i = run n (slice p want) i := by
  induction p generalizing m n with
  | nil => exact agree
  | cons a p ih =>
    change ∀ j ∈ prior a (need p want), _ at agree
    rw [slice]
    split
    · rename_i live
      apply ih (update m a) (update n a)
      intro i hi
      by_cases eq : i = a.dst
      · subst i
        have h := same_gather a.inputs (m:=m) (n:=n)
          (fun j hj => agree _ ((inputs _ _ _).mpr (.inl ⟨live,hj⟩)))
        simp [update,put,h]
      · simpa [update,put,eq] using agree i ((inputs _ _ _).mpr (.inr ⟨hi,eq⟩))
    · rename_i dead
      apply ih (update m a) n
      intro i hi
      have ne : i ≠ a.dst := fun e => dead (e ▸ hi)
      simpa [update,put,ne] using agree i ((inputs _ _ _).mpr (.inr ⟨hi,ne⟩))

/-- Every live initial slot is necessary for unconstrained words, even if
the implementation chooses an arbitrary decoder of the other slots. -/
theorem essential (p : List (Move S)) (want : List S) (j : S) :
    j ∈ need p want ↔ ∃ m n : Bank S, (∀ i, i ≠ j → m i = n i) ∧
      ∃ d ∈ want, run m p d ≠ run n p d := by
  constructor
  · intro hj
    let m : Bank S := fun i => if i = j then 1 else 0
    let n : Bank S := fun _ => 0
    refine ⟨m,n,fun i hi => by simp [m,n,hi],?_⟩
    obtain ⟨d,hd,h⟩ := (transport p want m 0).mpr ⟨j,hj,by simp [m]⟩
    refine ⟨d,hd,fun e => ?_⟩
    rw [e] at h
    obtain ⟨_,_,bad⟩ := (transport p want n 0).mp ⟨_,hd,h⟩
    simp [n] at bad
  · rintro ⟨m,n,same,d,hd,ne⟩
    apply Classical.byContradiction
    intro no
    exact ne (invisible (local_run p (fun v : Bank S => v)) m n want
      (fun i hi => same _ (fun eq => no (eq ▸ hi))) d hd)

/-! The direct fragment. Assignment, clear and in-place union are each
one indexed update. General fan-in uses a scratch accumulator, so the
old destination may itself occur anywhere in the input list. -/
inductive Op (S : Type)
  | clear (d : S)
  | assign (d i : S)
  | merge (d i : S)
  | load (i : S)
  | add (i : S)
  | store (d : S)

def exec (m : Bank S) (r : Nat) : List (Op S) → Bank S
  | [] => m
  | .clear d :: p => exec (put m d 0) r p
  | .assign d i :: p => exec (put m d (m i)) r p
  | .merge d i :: p => exec (put m d (m d ||| m i)) r p
  | .load i :: p => exec m (m i) p
  | .add i :: p => exec m (r ||| m i) p
  | .store d :: p => exec (put m d r) r p

def block (a : Move S) : List (Op S) :=
  match a.inputs with
  | [] => [.clear a.dst]
  | [i] => [.assign a.dst i]
  | i :: j :: is =>
    if i = a.dst ∧ is = [] then [.merge a.dst j]
    else .load i :: (j::is).map Op.add ++ [.store a.dst]

def price (a : Move S) :=
  match a.inputs with
  | i :: _ :: is => if i = a.dst ∧ is = [] then 1 else is.length + 3
  | _ => 1

theorem accumulate (m : Bank S) (r : Nat) (xs : List S) (p : List (Op S)) :
    exec m r (xs.map Op.add ++ p) = exec m (r ||| gather m xs) p := by
  induction xs generalizing r with
  | nil => simp [gather]
  | cons x xs ih => simp [exec,gather,ih,Nat.or_assoc]

theorem one (a : Move S) (m : Bank S) (r : Nat) (p : List (Op S)) :
    (∃ r', exec m r (block a ++ p) = exec (update m a) r' p) ∧
      (block a).length = price a := by
  obtain ⟨d,_ | ⟨i,_ | ⟨j,is⟩⟩⟩ := a
  · exact ⟨⟨r,rfl⟩,rfl⟩
  · exact ⟨⟨r,by simp [exec,block,update,gather]⟩,rfl⟩
  · by_cases special : i = d ∧ is = []
    · obtain ⟨rfl,rfl⟩ := special
      exact ⟨⟨r,by simp [exec,block,update,gather]⟩,by simp [block,price]⟩
    · refine ⟨⟨gather m (i::j::is),?_⟩,?_⟩
      · simp only [block,ite_eq_right special,List.append_assoc,List.cons_append,List.nil_append,exec,
          accumulate,update,gather]
      · simp [block,price,special]

theorem compiled (p : List (Move S)) (m : Bank S) (r : Nat) :
    exec m r (p.flatMap block) = run m p ∧
    (p.flatMap block).length = (p.map price).sum := by
  induction p generalizing m r with
  | nil => exact ⟨rfl,rfl⟩
  | cons a p ih =>
    obtain ⟨⟨v,eq⟩,size⟩ := one a m r (p.flatMap block)
    rw [List.flatMap_cons,eq,List.length_append,size,List.map_cons,List.sum_cons,
      (ih m r).2]
    exact ⟨(ih _ v).1,rfl⟩

theorem direct (p : List (Move S)) (d : S) (m : Bank S) (r k : Nat) :
    let ops := (slice p [d]).flatMap block
    ((exec m r ops d).testBit k = true ↔ ∃ i ∈ need p [d], (m i).testBit k = true) ∧
      ops.length = ((slice p [d]).map price).sum := by
  have ok := compiled (slice p [d]) m r
  have eq := sliced p [d] m m (fun _ _ => rfl) d (by simp)
  refine ⟨?_,ok.2⟩
  rw [ok.1,← eq]
  exact delivered p d m k

end Koto.Spindle
