import MovingTerm

/-! Derive the placement instead of taking a cycle as input.
Only the first field is a free choice in a strongly connected group. -/
namespace Koto.ConvoyOrder
open MovingScan
variable {A : Type} (needs : A → List A)

def Fits (known : List A) (x : A) : List A → Prop
  | [] => needs x ⊆ known
  | y::ys => needs x ⊆ y::known ∧ Fits (y::known) y ys

def Connected (group : List A) :=
  ∀ p : List A, p ⊆ group → p ≠ [] → (∀ i ∈ p, needs i ⊆ p) → group ⊆ p

def Finished (known : List A) (x : A) :=
  ∀ i ∈ known, i ≠ x → needs i ⊆ known

variable [DecidableEq A]

def next (known : List A) (x : A) := (needs x).find? fun a => decide (a ∉ known)

def follow (known : List A) (x : A) : Nat → Option (List A)
  | 0 => if next needs known x = none then some [] else none
  | n+1 => do
    let y ← next needs known x
    if (needs x).all (fun a => decide (a ∈ y::known)) then
      return y :: (← follow (y::known) y n)
    else none

theorem exhausted (p : List A) (x : A) :
    next needs p x = none ↔ needs x ⊆ p := by
  simp [next,List.find?_eq_none,List.subset_def]

theorem sound (p : List A) (x : A) (n : Nat) (xs : List A)
    (h : follow needs p x n = some xs) : Fits needs p x xs := by
  induction n generalizing p x xs with
  | zero =>
    rw [follow] at h
    split at h
    next e =>
      cases h
      exact (exhausted _ _ _).mp e
    contradiction
  | succ n ih =>
    rw [follow] at h
    cases e : next needs p x <;> simp [e] at h
    obtain ⟨can,eq⟩ := h
    obtain ⟨ys,tail,e⟩ := Option.bind_eq_some_iff.mp eq
    simp at e
    subst xs
    exact ⟨fun _ m => List.mem_cons.mpr (can _ m),ih _ _ _ tail⟩

theorem forced {group : List A} (connected : Connected needs group) (p : List A)
    (x : A) (ys : List A) (has : x ∈ p) (done : Finished needs p x)
    (perm : (ys ++ p).Perm group) (clean : group.Nodup) (good : Fits needs p x ys) :
    follow needs p x ys.length = some ys := by
  induction ys generalizing p x with
  | nil =>
    have e := (exhausted needs p x).mpr good
    simp [follow,e]
  | cons y ys ih =>
    obtain ⟨here,later⟩ := good
    have yout : y ∉ p := fun m =>
      (List.nodup_cons.mp (perm.symm.nodup clean)).1 (List.mem_append_right _ m)
    have step : next needs p x = some y := by
      cases h : next needs p x with
      | none =>
        have sub : p ⊆ group := fun _ m => perm.subset (List.mem_append_right _ m)
        have all : ∀ i ∈ p, needs i ⊆ p := by
          intro i hi
          by_cases eq : i = x
          · subst i; exact (exhausted _ _ _).mp h
          exact done i hi eq
        have total := connected p sub (List.ne_nil_of_mem has) all
        exact False.elim (yout (total (perm.subset (.head _))))
      | some z =>
        have m := List.mem_of_find?_eq_some h
        unfold next at h
        have miss : z ∉ p := by simpa using List.find?_some h
        rw [(List.mem_cons.mp (here m)).resolve_right miss]
    have fin : Finished needs (y::p) y := by
      intro i mem ne
      by_cases eq : i = x
      · subst i; exact here
      exact fun _ m => .tail _ (done i ((List.mem_cons.mp mem).resolve_left ne) eq m)
    have rest : (ys ++ y::p).Perm group := (List.perm_middle).trans perm
    have tail := ih (y::p) y (.head _) fin rest later
    simp [follow,step,tail]
    exact fun _ m d => (List.mem_cons.mp (here m)).resolve_left d

def candidate (group : List A) (x : A) : Option (A × List A) := do
  let xs ← follow needs [x] x (group.length-1)
  if (x::xs).Perm group then some (x,xs) else none

def choose (group : List A) := group.findSome? (candidate needs group)

theorem issued {group : List A} {x : A} {xs : List A}
    (h : choose needs group = some (x,xs)) :
    (x::xs).Perm group ∧ Fits needs [x] x xs := by
  obtain ⟨_,a,_,_,issuedAt,_⟩ := List.findSome?_eq_some_iff.mp h
  obtain ⟨tail,e,yes⟩ := Option.bind_eq_some_iff.mp issuedAt
  split at yes
  next good =>
    cases yes
    exact ⟨good,sound needs _ _ _ _ e⟩
  contradiction

theorem pinned {group : List A} (connected : Connected needs group) (clean : group.Nodup)
    {x : A} {xs : List A} (perm : (x::xs).Perm group) (fits : Fits needs [x] x xs) :
    candidate needs group x = some (x,xs) := by
  have eligible : (xs ++ [x]).Perm group :=
    (List.perm_append_comm (l₁:=xs) (l₂:=[x])).trans perm
  have f := forced needs connected [x] x xs (.head _)
    (by intro y h ne; exact False.elim (ne (List.mem_singleton.mp h))) eligible clean fits
  have count : group.length - 1 = xs.length := by rw [← perm.length_eq]; simp
  simp [candidate,count,f,perm]

theorem unique {group : List A} (connected : Connected needs group) (clean : group.Nodup)
    {x : A} {xs ys : List A} (p : (x::xs).Perm group) (q : (x::ys).Perm group)
    (l : Fits needs [x] x xs) (r : Fits needs [x] x ys) : xs = ys :=
  (Prod.mk.inj (Option.some.inj ((pinned needs connected clean p l).symm.trans
    (pinned needs connected clean q r)))).2

theorem complete {group : List A} (connected : Connected needs group) (clean : group.Nodup) :
    choose needs group = none ↔
      ¬ ∃ x xs, (x::xs).Perm group ∧ Fits needs [x] x xs := by
  constructor
  · rintro noneLeft ⟨x,xs,p,f⟩
    have h := List.findSome?_eq_none_iff.mp noneLeft x (p.subset (.head _))
    rw [pinned needs connected clean p f] at h
    contradiction
  intro no
  cases e : choose needs group with
  | none => rfl
  | some pair =>
    obtain ⟨x,xs⟩ := pair
    exact False.elim (no ⟨x,xs,issued needs e⟩)

omit [DecidableEq A] in
theorem visits (p : List A) (x : A) (xs : List A) :
    Fits needs p x xs ↔ ∀ s ∈ order p x xs, needs s.field ⊆ s.known := by
  induction xs generalizing p x with
  | nil => simp [Fits,order]
  | cons y ys ih =>
    rw [Fits,ih]
    simp only [order,List.forall_mem_cons]

open MovingTerm MovingNeeds
variable {V W : Type}

theorem semantic (t : A → Term A V W) {v w : V} (d : v ≠ w) (x : A) (xs : List A) :
    Fits (fun i => inputs (t i)) [x] x xs ↔
      ∃ code, Realizes (fun i => eval (t i)) (sites x xs) [] code := by
  rw [visits,derive d]
  simp only [request,List.subset_def,List.mem_eraseDups,List.mem_flatMap,List.mem_filter,
    decide_eq_true_eq,List.not_mem_nil,exists_imp,and_imp,sites]
  exact ⟨fun h _ s m i miss => miss (h s m i),fun h s m a i => Classical.byContradiction (h s m i)⟩

end Koto.ConvoyOrder
