import Proof.KernelInspect
import Proof.StagedExecution

/-! Preparing an argument that contains runner observations. A slot stands
    for a retained frontier, not an answer to its suspended operation.
    Only the unrestricted projection of the observation enters the body. -/
namespace Koto.Argument
open RunnerBoundary (Term Ty Value Typed Step owners unrestricted)
open StagedExecution (Contract Supplies Evaluates)

def width : Ty → Nat
  | .frontier => 1
  | .pair a b => width a + width b
  | _ => 0

theorem free (h : unrestricted t) : width t = 0 := by
  induction t with
  | handle | frontier => contradiction
  | pure => rfl
  | pair _ _ l r => simp [width,l h.1,r h.2]

/-- Remove only the views. A handle remains in the input inventory. -/
def project : Term → Term
  | .observe => .pure .unit
  | .pair e f => .pair (project e) (project f)
  | .fst e => .fst (project e)
  | .snd e => .snd (project e)
  | e => e

def plain : Ty → Ty
  | .frontier => .pure .unit
  | .pair a b => .pair (plain a) (plain b)
  | t => t

theorem inventory (e : Term) : owners (project e) = owners e := by
  induction e <;> simp_all [project,owners]

theorem plain_free (h : unrestricted t) : unrestricted (plain t) := by
  induction t with
  | handle | frontier => contradiction
  | pure => trivial
  | pair _ _ l r => exact ⟨l h.1,r h.2⟩

theorem typing (h : Typed e t) : Typed (project e) (plain t) := by
  induction h with
  | handle => exact .handle
  | pure h => exact .pure h
  | observe => exact .pure .unit
  | pair _ _ l r => exact .pair l r
  | fst _ un ih => exact .fst ih (plain_free un)
  | snd _ un ih => exact .snd ih (plain_free un)

def contract (c : Contract) : Contract := { c with argument := plain c.argument }

theorem supply (h : Supplies c e) : Supplies (contract c) (project e) := by
  obtain ⟨unique,ty,perm⟩ := RunnerBoundary.judgment_iff.mp h.1
  exact ⟨RunnerBoundary.judgment_iff.mpr ⟨unique,typing ty,by rw [inventory]; exact perm⟩,
    (inventory e).trans h.2⟩

inductive Decision where
  | ready
  | next (term : Term)
  | invalid

/-- Count the observations before the next ordinary reduction. A right
    operand contributes nothing while its left operand is computing. -/
def inspect : Term → Nat × Decision
  | .handle _ => (0,.ready)
  | .pure e => (0,match Kernel.Pure.tick e with
    | .value => .ready
    | .next f => .next (.pure f)
    | .invalid => .invalid)
  | .observe => (1,.ready)
  | .pair e f =>
    let (n,x) := inspect e
    match x with
    | .next e' => (n,.next (.pair e' f))
    | .invalid => (n,.invalid)
    | .ready =>
      let (m,y) := inspect f
      (n+m,match y with
        | .next f' => .next (.pair e f')
        | d => d)
  | .fst e => projection .fst (fun a _ => a) e (inspect e)
  | .snd e => projection .snd (fun _ b => b) e (inspect e)
where
  projection (wrap : Term → Term) (pick : Term → Term → Term) (e : Term) (x : Nat × Decision) : Nat × Decision :=
    (x.1,match x.2, e with
      | .next f, _ => .next (wrap f)
      | .ready, .pair a b => .next (pick a b)
      | _, _ => .invalid)

inductive Sound (e : Term) (t : Ty) : Nat × Decision → Prop where
  | ready : Value (project e) → Sound e t (width t,.ready)
  | next : n ≤ width t → Typed f t → Step (project e) (project f) →
      n ≤ (inspect f).1 → Sound e t (n,.next f)

private theorem left_le (a b : Term) : (inspect a).1 ≤ (inspect (.pair a b)).1 := by
  rw [inspect]
  rcases inspect a with ⟨n,x⟩
  rcases inspect b with ⟨m,y⟩
  cases x <;> simp

theorem ready (ty : Typed e t) (v : Value (project e)) :
    inspect e = (width t,.ready) := by
  induction ty with
  | handle | observe => rfl
  | pure => cases v with | pure h => rw [inspect,Kernel.Pure.value h]; rfl
  | pair _ _ ih jh =>
    cases v with | pair x y => rw [inspect,ih x,jh y]; rfl
  | fst | snd => cases v

private theorem components (ty : Typed e (.pair a b)) (h : Value (project e)) :
    ∃ l r, e = .pair l r ∧ Typed l a ∧ Typed r b ∧ Value (project l) ∧ Value (project r) := by
  cases ty with
  | pair l r => cases h with | pair x y => exact ⟨_,_,rfl,l,r,x,y⟩
  | fst | snd => cases h

theorem inspect_sound (ty : Typed e t) : Sound e t (inspect e) := by
  induction ty with
  | handle => exact .ready .handle
  | observe => exact .ready (.pure .unit)
  | pure h =>
    rcases RecursiveFunctions.progress h with v | ⟨f,s⟩
    · rw [inspect,Kernel.Pure.value v]
      exact .ready (.pure v)
    · rw [inspect,Kernel.Pure.next s]
      exact .next (Nat.zero_le _) (.pure (RecursiveFunctions.preservation s h)) (.pure s)
        (Nat.zero_le _)
  | @pair e a f b l r ih jh =>
    rw [inspect]
    generalize he : inspect e = ue at ih ⊢
    cases ih with
    | next bound ty step mono =>
      exact .next (Nat.le_trans bound (Nat.le_add_right _ _)) (.pair ty r)
        (.left step) (Nat.le_trans mono (left_le _ _))
    | ready done =>
      generalize hf : inspect f = uf at jh ⊢
      cases jh with
      | ready ok => exact .ready (.pair done ok)
      | next bound ty step mono =>
        refine .next (Nat.add_le_add_left bound _) (.pair l ty) (.right done step) ?_
        rw [inspect,he]
        simpa using Nat.add_le_add_left mono (width a)
  | @fst e a b h un ih =>
    rw [inspect]
    generalize he : inspect e = u at ih ⊢
    cases ih with
    | next bound ty step mono =>
      exact .next (by simpa [width, free un] using bound) (.fst ty un) (.fst step) mono
    | ready done =>
      obtain ⟨l,r,rfl,lt,rt,x,y⟩ := components h done
      refine .next (by simp [width,free un]) lt (.first x y) ?_
      simp [ready lt x,width,free un]
  | @snd e a b h un ih =>
    rw [inspect]
    generalize he : inspect e = u at ih ⊢
    cases ih with
    | next bound ty step mono =>
      exact .next (by simpa [width, free un] using bound) (.snd ty un) (.snd step) mono
    | ready done =>
      obtain ⟨l,r,rfl,lt,rt,x,y⟩ := components h done
      refine .next (by simp [width,free un]) rt (.second x y) ?_
      simp [ready rt y,width,free un]


structure Pending where
  term : Term
  used : Nat

inductive Result where
  | blocked
  | advance (next : Pending)
  | finish
  | invalid

def tick (capacity : Nat) (s : Pending) : Result :=
  let (n,d) := inspect s.term
  if s.used < n then
    if s.used < capacity then .advance ⟨s.term,s.used+1⟩ else .blocked
  else match d with
    | .ready => .finish
    | .next f => .advance ⟨f,s.used⟩
    | .invalid => .invalid

def iterate (advance : Pending → Result) : Pending → Nat → Option Pending
  | s, 0 => some s
  | s, k+1 => match advance s with
    | .advance u => iterate advance u k
    | _ => none

abbrev run (capacity : Nat) := iterate (tick capacity)

structure Valid (t : Ty) (cap : Nat) (s : Pending) : Prop where
  typed : Typed s.term t
  demand : s.used ≤ (inspect s.term).1
  room : s.used ≤ cap

theorem start (ty : Typed e t) : Valid t cap ⟨e,0⟩ :=
  ⟨ty,Nat.zero_le _,Nat.zero_le _⟩

theorem demanded (ty : Typed e t) : (inspect e).1 ≤ width t := by
  have h := inspect_sound ty
  generalize inspect e = i at h ⊢
  cases h with
  | ready => exact Nat.le_refl _
  | next bound _ _ _ => exact bound

theorem Valid.bound (ok : Valid t cap s) : s.used ≤ width t :=
  Nat.le_trans ok.demand (demanded ok.typed)

/-- The order of slot indices is the order of demand. Only an actual
    slot transition increases the used prefix. -/
inductive Progress (t : Ty) (cap : Nat) (s : Pending) : Result → Prop where
  | full : s.used = cap → s.used < (inspect s.term).1 → s.used < width t →
      Progress t cap s .blocked
  | claim : Valid t cap ⟨s.term,s.used+1⟩ →
      Progress t cap s (.advance ⟨s.term,s.used+1⟩)
  | step : Valid t cap ⟨f,s.used⟩ → Step (project s.term) (project f) →
      Progress t cap s (.advance ⟨f,s.used⟩)
  | done : Value (project s.term) → s.used = width t → Progress t cap s .finish

theorem progress (ok : Valid t cap s) : Progress t cap s (tick cap s) := by
  obtain ⟨ty,demand,room⟩ := ok
  have h := inspect_sound ty
  unfold tick
  by_cases more : s.used < (inspect s.term).1
  · simp only [more,ite_true]
    split
    · exact .claim ⟨ty,more,by assumption⟩
    · exact .full (by omega) more (Nat.lt_of_lt_of_le more (demanded ty))
  · simp only [more,ite_false]
    generalize inspect s.term = i at h demand more ⊢
    cases h with
    | ready v => exact .done v (Nat.le_antisymm demand (Nat.le_of_not_gt more))
    | next _ ty' step mono =>
      exact .step ⟨ty',Nat.le_trans demand mono,room⟩ step

/-- Count ordinary reductions independently of allocation. -/
inductive Steps : Term → Nat → Term → Prop where
  | nil : Steps e 0 e
  | cons : Step e f → Steps f k v → Steps e (k+1) v

theorem Steps.evaluates (steps : Steps e n v) (done : Value v) : Evaluates e v := by
  induction steps with
  | nil => exact .value done
  | cons s _ ih => exact .step s (ih done)

theorem Steps.owners (steps : Steps e n v) (ty : Typed e t) :
    RunnerBoundary.owners v = RunnerBoundary.owners e := by
  induction steps with
  | nil => rfl
  | cons s _ ih =>
    exact (ih (RunnerBoundary.preservation ty s)).trans (s.keeps ty).symm

theorem prefix_sound (ok : Valid t cap s) (ran : run cap s k = some u) :
    Valid t cap u ∧ s.used ≤ u.used ∧
    ∃ n, Steps (project s.term) n (project u.term) ∧ n + u.used = k + s.used := by
  induction k generalizing s with
  | zero => cases Option.some.inj ran; exact ⟨ok,Nat.le_refl _,0,.nil,by simp⟩
  | succ k ih =>
    have h := progress ok
    rw [run,iterate] at ran
    generalize tick cap s = d at h ran
    cases h with
    | full | done => contradiction
    | claim next =>
      obtain ⟨last,bound,n,steps,cost⟩ := ih next ran
      simp only at bound cost
      exact ⟨last,by omega,n,steps,by omega⟩
    | step next step =>
      obtain ⟨last,bound,n,steps,cost⟩ := ih next ran
      simp only at bound cost
      exact ⟨last,bound,n+1,.cons step steps,by omega⟩

theorem residual (sup : Supplies c e) (ran : run cap ⟨e,0⟩ k = some u) :
    Supplies c u.term ∧ u.used ≤ width c.argument ∧ Progress c.argument cap u (tick cap u) := by
  obtain ⟨ok,_,_,steps,_⟩ := prefix_sound (start sup.1.2.exact.1) ran
  have held := steps.owners (typing sup.1.2.exact.1)
  simp only [inventory] at held
  exact ⟨⟨RunnerBoundary.judgment_iff.mpr
    ⟨sup.1.1,ok.typed,by rw [held,sup.2]⟩,held.trans sup.2⟩,
    ok.bound,progress ok⟩

private theorem deterministic (a : Step e f) (b : Step e g) : f = g := by
  induction a generalizing g with
  | pure s => cases b with | pure r => rw [RecursiveFunctions.deterministic s r]
  | left h ih =>
    cases b with
    | left s => rw [ih s]
    | right v => exact (v.no_step h).elim
  | right v h ih =>
    cases b with
    | left s => exact (v.no_step s).elim
    | right _ s => rw [ih s]
  | fst h ih =>
    cases b with
    | fst s => rw [ih s]
    | first v w => exact ((Value.pair v w).no_step h).elim
  | snd h ih =>
    cases b with
    | snd s => rw [ih s]
    | second v w => exact ((Value.pair v w).no_step h).elim
  | first v w =>
    cases b with
    | fst s => exact ((Value.pair v w).no_step s).elim
    | first => rfl
  | second v w =>
    cases b with
    | snd s => exact ((Value.pair v w).no_step s).elim
    | second => rfl

theorem complete (ok : Valid t cap s) (room : width t ≤ cap)
    (steps : Steps (project s.term) n v) (val : Value v) (cost : n + width t = k + s.used) :
    ∃ u, run cap s k = some u ∧ tick cap u = .finish ∧ project u.term = v := by
  induction k generalizing s n with
  | zero =>
    have bound := ok.bound
    have paid : s.used = width t := by omega
    have zero : n = 0 := by omega
    subst n
    cases steps
    exact ⟨s,rfl,by simp [tick,ready ok.typed val,paid],rfl⟩
  | succ k ih =>
    have h := progress ok
    rw [run,iterate]
    generalize tick cap s = d at h ⊢
    cases h with
    | full _ _ debt => omega
    | claim next => exact ih next steps (by simp only; omega)
    | step next move =>
      cases steps with
      | nil => exact (val.no_step move).elim
      | cons first rest =>
        cases deterministic move first
        exact ih next rest (by simp only; omega)
    | done value _ =>
      cases steps with
      | nil => omega
      | cons first => exact (value.no_step first).elim

/-- Every successful preparation has exactly one slot transition per
    frontier in the type. All other transitions are ordinary reductions
    of the projection, in order. Neither direction assumes termination. -/
theorem exact_cost (ty : Typed e t) :
    (∃ u, run cap ⟨e,0⟩ k = some u ∧ tick cap u = .finish ∧ project u.term = v) ↔
    width t ≤ cap ∧ Value v ∧ ∃ n, Steps (project e) n v ∧ k = n + width t := by
  constructor
  · rintro ⟨u,ran,done,rfl⟩
    obtain ⟨ok,_,n,steps,cost⟩ := prefix_sound (start ty) ran
    have h := progress ok
    rw [done] at h
    cases h with
    | done value used =>
      exact ⟨used ▸ ok.room,value,n,steps,by simpa [used] using cost.symm⟩
  · rintro ⟨room,val,n,steps,rfl⟩
    exact complete (start ty) room steps val rfl

theorem capacity (ty : Typed e t) :
    (∃ k u, run cap ⟨e,0⟩ k = some u ∧ tick cap u = .finish ∧ project u.term = v) ↔
    width t ≤ cap ∧ Evaluates (project e) v := by
  constructor
  · rintro ⟨k,r⟩
    obtain ⟨room,done,n,steps,_⟩ := (exact_cost ty).mp r
    exact ⟨room,steps.evaluates done⟩
  · rintro ⟨room,ev⟩
    have counted : ∀ x y, Evaluates x y → Value y ∧ ∃ n, Steps x n y := by
      intro x y h
      induction h with
      | value v => exact ⟨v,0,.nil⟩
      | step s _ ih =>
        obtain ⟨ok,n,steps⟩ := ih
        exact ⟨ok,n+1,.cons s steps⟩
    obtain ⟨val,n,steps⟩ := counted _ _ ev
    exact ⟨n + width t,(exact_cost ty).mpr ⟨room,val,n,steps,rfl⟩⟩

/-- With a reservation, there is no capacity comparison on the path
    that installs a frontier. The demand test still enforces order. -/
def reserved (s : Pending) : Result :=
  let (n,d) := inspect s.term
  if s.used < n then .advance ⟨s.term,s.used+1⟩
  else match d with
    | .ready => .finish
    | .next f => .advance ⟨f,s.used⟩
    | .invalid => .invalid

theorem reserve_tick (ok : Valid t cap s) (enough : width t ≤ cap) :
    tick cap s = reserved s := by
  unfold tick reserved
  by_cases more : s.used < (inspect s.term).1
  · simp [more,Nat.lt_of_lt_of_le more (Nat.le_trans (demanded ok.typed) enough)]
  · simp [more]

theorem reserve (ok : Valid t cap s) (enough : width t ≤ cap) (k : Nat) :
    run cap s k = iterate reserved s k := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    have h := progress ok
    unfold run
    rw [iterate,iterate,← reserve_tick ok enough]
    generalize tick cap s = d at h ⊢
    cases h with
    | full | done => rfl
    | claim next | step next => exact ih next

/-- Extend the same slab in place. A previously accepted prefix does
    not have to run again, even if its last state is blocked. -/
theorem grow (ran : run cap s n = some u) (more : cap ≤ larger) (k : Nat) :
    run larger s (n+k) = run larger u k := by
  induction n generalizing s with
  | zero => cases Option.some.inj ran; rw [Nat.zero_add]
  | succ n ih =>
    rw [run,iterate] at ran
    cases h : tick cap s <;> rw [h] at ran <;> try contradiction
    rename_i next
    have h' : tick larger s = .advance next := by
      unfold tick at h ⊢
      by_cases needs : s.used < (inspect s.term).1
      · by_cases room : s.used < cap
        · simpa [needs,room,Nat.lt_of_lt_of_le room more] using h
        · simp [needs,room] at h
      · simpa [needs] using h
    rw [Nat.succ_add,run,iterate,h']
    exact ih ran

end Koto.Argument
