import MovingDelay

/-! One sampled input per name. At a deposit the next old value is
available. Reclosing the first port displaces only the hole. -/
namespace Koto.MovingScan
open MovingNeeds MovingDelay
variable {A V W : Type} [DecidableEq A]

structure Site (A : Type) where
  field : A
  known : List A

def order (past : List A) (x : A) : List A → List (Site A)
  | [] => [⟨x,past⟩]
  | y::ys => ⟨x,y::past⟩ :: order (y::past) y ys

def sites (x : A) (xs : List A) := order [x] x xs

def due (f : A → (A → V) → W) (ss : List (Site A)) (a : A) :=
  ∃ s ∈ ss, Need (f s.field) a ∧ a ∉ s.known

def request (reads : A → List A) (ss : List (Site A)) :=
  (ss.flatMap fun s => (reads s.field).filter fun a => decide (a ∉ s.known)).eraseDups

variable (f : A → (A → V) → W)

theorem exactRequests (reads : A → List A)
    (h : ∀ i a, a ∈ reads i ↔ Need (f i) a) (ss : List (Site A)) (a : A) :
    a ∈ request reads ss ↔ due f ss a := by
  simp [request,due,List.mem_eraseDups,h]

def note (mem : A → Option V) (a : A) (v : V) :=
  fun i => if i = a then some v else mem i

def collect (u : A → V) (xs : List A) : A → Option V :=
  xs.foldr (fun a m => note m a (u a)) (fun _ => none)

theorem sampled (u : A → V) (xs : List A) (i : A) :
    collect u xs i = if i ∈ xs then some (u i) else none := by
  induction xs with
  | nil => simp [collect]
  | cons a xs ih =>
    change note (collect u xs) a (u a) i = _
    by_cases e : i = a <;> simp [note,e,ih]

def scan (v : V) (u : A → V) (mem : A → Option V) (x : A) : List A → List W
  | [] => [emit f v x mem]
  | y::ys =>
    let m := note mem y (u y)
    emit f v x m :: scan v u m y ys

theorem streaming (v : V) (u : A → V) (pre past : List A) (x : A) (xs : List A) :
    scan f v u (collect u (past ++ pre)) x xs =
      (order past x xs).map fun s => emit f v s.field (collect u (s.known ++ pre)) := by
  induction xs generalizing past x with
  | nil => rfl
  | cons y ys ih =>
    exact congrArg (List.cons (emit f v x (collect u (y::(past ++ pre))))) (ih (y::past) y)

def Realizes (ss : List (Site A)) (pre : List A) (code : Site A → (A → Option V) → W) :=
  ∀ u : A → V, (ss.map fun s => code s (collect u (s.known ++ pre))) =
    ss.map fun s => f s.field u

theorem unavoidable (ss : List (Site A)) (pre : List A) {code}
    (ok : Realizes f ss pre code) (a : A) (owed : due f ss a) : a ∈ pre := by
  obtain ⟨s,h,⟨u,v,e,ne⟩,late⟩ := owed
  apply Classical.byContradiction
  intro absent
  have eq : collect u (s.known ++ pre) = collect v (s.known ++ pre) := by
    funext i
    rw [sampled,sampled]
    split
    next has => rw [e i (by rintro rfl; simp [late,absent] at has)]
    rfl
  apply ne
  have atU := List.map_eq_map_iff.mp (ok u) s h
  have atV := List.map_eq_map_iff.mp (ok v) s h
  exact atU.symm.trans ((congrArg (code s) eq).trans atV)

theorem enough (v : V) (loc : ∀ i, Local (f i)) (ss : List (Site A)) (pre : List A)
    (cover : ∀ a, due f ss a → a ∈ pre) :
    Realizes f ss pre (fun s => emit f v s.field) := by
  intro u
  apply List.map_eq_map_iff.mpr
  intro s h
  apply (principal (loc s.field) (Need (f s.field))).mpr (fun _ e => e)
  intro a need
  have has : a ∈ s.known ++ pre := by
    by_cases early : a ∈ s.known
    · exact List.mem_append_left _ early
    exact List.mem_append_right _ (cover a ⟨s,h,need,early⟩)
  simp only [sampled,has,ite_true,Option.getD_some]

theorem synthesize (v : V) (loc : ∀ i, Local (f i)) (x : A) (xs pre : List A) :
    ((∃ code, Realizes f (sites x xs) pre code) ↔
      ∀ a, due f (sites x xs) a → a ∈ pre) ∧
    ((∃ code, Realizes f (sites x xs) pre code) ↔
      ∀ u, scan f v u (collect u (x::pre)) x xs =
        (sites x xs).map fun s => f s.field u) := by
  have eq (u : A → V) := streaming f v u pre [x] x xs
  constructor
  · exact ⟨fun ⟨_,ok⟩ => unavoidable f _ _ ok, fun c => ⟨_,enough f v loc _ _ c⟩⟩
  constructor
  · rintro ⟨code,ok⟩ u
    exact (eq u).trans (enough f v loc _ pre (unavoidable f _ _ ok) u)
  exact fun good => ⟨fun s => emit f v s.field,fun u => (eq u).symm.trans (good u)⟩

end Koto.MovingScan
