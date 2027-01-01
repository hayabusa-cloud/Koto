import HelmSolve

/-! Each endpoint only knows its own state. A wire is named by its
writer, reader and local channel name. Capacities include zero. -/
namespace Koto.HelmCell
open HelmHead

abbrev Wire (I P : Type) := I × I × P

inductive Next (I P X Y R : Type) where
  | send (to : I) (p : P) (x : X) (next : R)
  | read (src : I) (p : P) (resume : X → R)
  | give (y : Y) (next : R)
  | halt

inductive Act (I P X Y : Type) where
  | send (to : I) (p : P) (x : X)
  | read (src : I) (p : P) (x : X)
  | give (y : Y)
  deriving Repr

structure State (I P X R : Type) where
  reg : I → R
  mail : Wire I P → List X

abbrev Local (I P X Y R : Type) := I → R → Next I P X Y R

variable {I P X Y R : Type}

def visible : Act I P X Y → Bool
  | .give _ => true
  | _ => false

def inspect (cap : Wire I P → Nat) (q : Wire I P → List X) (i : I) :
    Next I P X Y R → Head I (Act I P X Y) R
  | .send j p x r => if (q (i,j,p)).length < cap (i,j,p) then .fire (.send j p x) r else .wait j
  | .read j p k => match q (j,i,p) with
    | [] => .wait j
    | x::_ => .fire (.read j p x) (k x)
  | .give y r => .fire (.give y) r
  | .halt => .stop

variable [DecidableEq I] [DecidableEq P]

def edit (i : I) (a : Act I P X Y) (k : Wire I P) (l : List X) :=
  match a with
  | .send j p x => if k = (i,j,p) then l ++ [x] else l
  | .read j p _ => if k = (j,i,p) then l.tail else l
  | .give _ => l

def update (s : State I P X R) (i : I) (a : Act I P X Y) (r : R) : State I P X R :=
  ⟨fun j => if j = i then r else s.reg j,fun k => edit i a k (s.mail k)⟩

def compile (cap : Wire I P → Nat) (localCode : Local I P X Y R) :
    Code I (Act I P X Y) (State I P X R) := fun s i =>
  match inspect cap s.mail i (localCode i (s.reg i)) with
  | .fire a r => .fire a (update s i a r)
  | .wait j => .wait j
  | .stop => .stop

variable {cap : Wire I P → Nat} {prog : Local I P X Y R} {s t : State I P X R}
  {i j : I} {a b : Act I P X Y} {r u : R}

theorem fires : compile cap prog s i = .fire a t ↔
    ∃ r, inspect cap s.mail i (prog i (s.reg i)) = .fire a r ∧ t = update s i a r := by
  unfold compile
  split <;> simp_all
  constructor
  · rintro ⟨rfl,rfl⟩
    exact ⟨_,⟨rfl,rfl⟩,rfl⟩
  rintro ⟨_,⟨rfl,rfl⟩,rfl⟩
  exact ⟨rfl,rfl⟩

def valid (cap : Wire I P → Nat) (s : State I P X R) (j : I) (b : Act I P X Y) : Prop :=
    match b with
    | .send l p _ => (s.mail (j,l,p)).length < cap (j,l,p)
    | .read l p x => ∃ xs, s.mail (l,j,p) = x::xs
    | .give _ => True

omit [DecidableEq I] [DecidableEq P] in
theorem sends (h : inspect cap s.mail j (prog j (s.reg j)) = .fire b u) :
    valid cap s j b := by
  generalize prog j (s.reg j) = cmd at h
  cases cmd with
  | halt => contradiction
  | give => cases h; trivial
  | send =>
    simp only [inspect] at h
    split at h
    · cases h; assumption
    contradiction
  | read =>
    simp only [inspect] at h
    split at h
    · contradiction
    cases h
    exact ⟨_,by assumption⟩

theorem stable (ne : i ≠ j) (h : inspect cap s.mail i (prog i (s.reg i)) = .fire a r)
    {b : Act I P X Y} {u : R} :
    inspect cap (update s j b u).mail i (prog i ((update s j b u).reg i)) = .fire a r := by
  simp only [update,ne,ite_false]
  generalize prog i (s.reg i) = cmd at *
  cases cmd with
  | halt => contradiction
  | give => exact h
  | send l p x k =>
    simp only [inspect] at h
    split at h
    next bound =>
      cases h
      rw [inspect,ite_eq_left]
      cases b with
      | send => simpa [edit,ne] using bound
      | give => exact bound
      | read =>
        rw [edit]
        split
        · rw [List.length_tail]; omega
        exact bound
    contradiction
  | read l p k =>
    simp only [inspect] at h
    split at h
    · contradiction
    next x xs eq =>
      cases h
      cases b with
      | read => simp [inspect,edit,ne,eq]
      | give => simp [inspect,edit,eq]
      | send d q => rw [inspect,edit,eq]; by_cases z : (l,i,p) = (j,d,q) <;> simp only [z,↓reduceIte,List.cons_append]


theorem commute (ne : i ≠ j) (h : valid cap s i a) (g : valid cap s j b) :
    update (update s j b u) i a r = update (update s i a r) j b u := by
  simp only [update,State.mk.injEq]
  constructor
  · funext k
    by_cases m : k = i
    · subst k; simp [ne]
    simp [m]
  funext k
  cases a <;> cases b <;> simp only [edit] <;> split <;> split <;> try rfl
  all_goals
    first
    | grind
    | obtain ⟨xs,eq⟩ := h; subst k; rw [eq]; rfl
    | obtain ⟨xs,eq⟩ := g; subst k; rename_i z; rw [z,eq]; rfl

theorem laws (cap : Wire I P → Nat) (prog : Local I P X Y R) :
    Laws (compile cap prog) := by
  constructor
  · intro s t u i j a b ne x y
    obtain ⟨r,h,rfl⟩ := fires.mp x
    obtain ⟨v,g,rfl⟩ := fires.mp y
    exact ⟨_,fires.mpr ⟨_,stable ne h,rfl⟩,
      fires.mpr ⟨_,stable (Ne.symm ne) g,commute ne (sends h) (sends g)⟩⟩
  · intro s u i j k b h g n
    have ne : i ≠ j := fun e => by subst j; rw [h] at g; contradiction
    obtain ⟨v,_,rfl⟩ := fires.mp g
    have q : inspect cap s.mail i (prog i (s.reg i)) = .wait k := by
      unfold compile at h
      split at h <;> first | contradiction | cases h; assumption
    clear h
    have h := q
    simp only [compile,update,ne,ite_false]
    generalize prog i (s.reg i) = cmd at *
    cases cmd with
    | halt | give => contradiction
    | send l p x t =>
      simp only [inspect] at h
      split at h
      · contradiction
      next bound =>
        cases h
        cases b <;> simp [inspect,edit,ne,Ne.symm n,bound]
    | read l p resume =>
      simp only [inspect] at h
      split at h
      next eq =>
        cases h
        cases b <;> simp [inspect,edit,ne,Ne.symm n,eq]
      contradiction
  intro s u i j b h g
  have ne : i ≠ j := fun e => by subst j; rw [h] at g; contradiction
  obtain ⟨v,_,rfl⟩ := fires.mp g
  have q : inspect cap s.mail i (prog i (s.reg i)) = .stop := by
    unfold compile at h
    split at h <;> first | contradiction | assumption
  clear h
  have h := q
  simp only [compile,update,ne,ite_false]
  generalize prog i (s.reg i) = cmd at *
  cases cmd <;> simp only [inspect] at h <;> try rfl
  all_goals first | contradiction | split at h <;> contradiction

end Koto.HelmCell
