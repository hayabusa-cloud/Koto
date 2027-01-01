import MovingNeeds

/-! One sender sees one independent row. Every receiver has its own
observation of the simultaneous result. A missing link is a constant
encoder. Local knowledge can be supplied by an identity encoder. -/
namespace Koto.EbbView
open MovingNeeds
variable {A X Y Z M : Type} [DecidableEq A]

def put (u : A → X) (i : A) (x : X) := fun j => if j = i then x else u j

def Same (f : (A → X) → Y) (i : A) (x y : X) :=
  ∀ u, f (put u i x) = f (put u i y)

def Covers (f : (A → X) → Y) (code : A → X → M) :=
  ∀ i x y, code i x = code i y → Same f i x y

def view (code : A → X → M) (u : A → X) := fun i => code i (u i)

def Compiles (f : (A → X) → Y) (code : A → X → M) :=
  ∃ decode : (A → M) → Y, ∀ u, decode (view code u) = f u

theorem necessary {f : (A → X) → Y} {code : A → X → M} (h : Compiles f code) :
    Covers f code := by
  obtain ⟨decode,h⟩ := h
  intro i x y eq u
  rw [← h,← h (put u i y)]
  apply congrArg decode
  funext j
  by_cases e : j = i <;> simp [put,view,e,eq]

theorem together {f : (A → X) → Y} {code : A → X → M}
    (small : Local f) (cover : Covers f code) (u v : A → X)
    (eq : view code u = view code v) : f u = f v := by
  obtain ⟨xs,bound⟩ := small
  suffices h : ∀ ys : List A, ∀ t : A → X, view code u = view code t →
      (∀ i ∈ xs, i ∉ ys → u i = t i) → f u = f t from
    h xs v eq (fun _ m miss => False.elim (miss m))
  intro ys
  induction ys with
  | nil => exact fun t _ agree => bound u t (fun i m => agree i m (by simp))
  | cons i ys ih =>
    intro t same fixed
    have step := cover i _ _ (congrFun same i) t
    have last : put t i (t i) = t := by
      funext j
      by_cases e : j = i <;> simp [put,e]
    rw [last] at step
    refine Eq.trans (ih (put t i (u i)) ?_ ?_) step
    · funext j
      by_cases e : j = i
      · simp [view,put,e]
      simpa [view,put,e] using congrFun same j
    intro j m miss
    by_cases e : j = i
    · simp [put,e]
    simpa [put,e] using fixed j m (by simp [e,miss])

/-- An arbitrary opaque encoding admits a decoder precisely when
every single-sender collision is unobservable in every context. -/
theorem exact (f : (A → X) → Y) (code : A → X → M) (d : Y) (small : Local f) :
    Compiles f code ↔ Covers f code := by
  classical
  refine ⟨necessary,fun h => ?_⟩
  let decode := fun z => if w : ∃ u, view code u = z then f w.choose else d
  refine ⟨decode,fun u => ?_⟩
  have w : ∃ v, view code v = view code u := ⟨u,rfl⟩
  simp only [decode,dite_eq_left w]
  exact together small h _ _ w.choose_spec

theorem joint (f : (A → X) → Y) (g : (A → X) → Z) (code : A → X → M) :
    Covers (fun u => (f u,g u)) code ↔ Covers f code ∧ Covers g code := by
  refine ⟨fun h => ⟨?_,?_⟩,?_⟩
  · exact fun i x y e u => congrArg Prod.fst (h i x y e u)
  · exact fun i x y e u => congrArg Prod.snd (h i x y e u)
  rintro ⟨a,b⟩ i x y e u
  exact Prod.ext (a i x y e u) (b i x y e u)

theorem absent (f : (A → X) → Y) (i : A) :
    (∀ x y, Same f i x y) ↔ ¬ Need f i := by
  constructor
  · rintro h ⟨u,v,off,ne⟩
    have a (x : A → X) (ok : Agree (· ≠ i) u x) : put u i (x i) = x := by
      funext j
      by_cases e : j = i
      · simp [put,e]
      simp [put,e,ok j e]
    apply ne
    simpa only [a u (fun _ _ => rfl),a v off] using h (u i) (v i) u
  intro no x y u
  exact Classical.byContradiction fun ne => no ⟨_,_,fun j m => by simp [put,m],ne⟩

end Koto.EbbView
