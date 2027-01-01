import LoomThreshold

/-! The upper bound on histories persists with bounded input degree.
Fold every list of requirements using blind Boolean relays. -/
namespace Koto.Loom

open Chain History

variable {I : Type}

abbrev Wire (I : Type) := I ⊕ List I

def feeds : Wire I → List (Wire I)
  | .inl _ | .inr [] => []
  | .inr (i::l) => [.inl i,.inr l]

def ladder (p : Profile I) : Network I (Wire I) History Bool where
  stage := Sum.elim (fun _ => 0) List.length
  past := feeds
  before := by
    rintro (i|(_|⟨i,l⟩)) a h
    · contradiction
    · contradiction
    simp only [feeds,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl <;> simp
  raw e := match e with
    | .inl _ => Eq
    | .inr _ => fun _ _ => True
  hold _ := Eq
  menu _ := [false,true]
  fixed q := (∃ i, q = ⟨[.inl i],base,mark⟩) ∨
    ∃ l, ¬p (members l) ∧ q = ⟨[.inr l],mark,spare⟩
  want i q := q = ⟨[.inl i],base,spare⟩

def Binary {E W D : Type} (n : Network I E W D) :=
  (∀ e, (n.past e).length ≤ 2) ∧
  (∀ q, n.fixed q → q.inputs.length = 1) ∧
  ∀ i q, n.want i q → q.inputs.length = 1

theorem degree (p : Profile I) : Binary (ladder p) := by
  refine ⟨?_,?_,?_⟩
  · rintro (i|(_|⟨i,l⟩)) <;> simp [ladder,feeds]
  · rintro q (⟨i,rfl⟩|⟨l,_,rfl⟩) <;> rfl
  rintro i q rfl
  rfl

theorem blind {p : Profile I} {c : Code (Wire I) History Bool} (h : (ladder p).Legal c)
    (x y : History) (l : List I)
    (all : ∀ i ∈ l, c (.inl i,x) = c (.inl i,y)) :
    c (.inr l,x) = c (.inr l,y) := by
  induction l with
  | nil => exact h.2.1 _ _ _ (.inr ⟨trivial,fun _ k => False.elim (List.not_mem_nil k)⟩)
  | cons i l ih =>
    refine h.2.1 _ _ _ (.inr ⟨trivial,?_⟩)
    intro e m
    change e ∈ [Sum.inl i,Sum.inr l] at m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl
    · exact all _ List.mem_cons_self
    exact ih fun a m => all a (.tail _ m)

def foldWire (c : Code I History Bool) : Code (Wire I) History Bool
  | (.inl i,x) => c (i,x)
  | (.inr l,x) => l.all fun i => c (i,x)

theorem fold_local (c : Code I History Bool) (p : Profile I) (e : Wire I) (x y : History) :
    (ladder p).Send e x y (foldWire c) := by
  rintro (rfl|⟨h,m⟩)
  · rfl
  rcases e with i|(_|⟨i,l⟩)
  · cases h
    rfl
  · rfl
  have a := m (.inl i) List.mem_cons_self
  have b := m (.inr l) (.tail _ List.mem_cons_self)
  simp only [foldWire,List.all_cons] at a b ⊢
  rw [a,b]

theorem binary_sound {p : Profile I} (f : Finitary p) : sub (ladder p).admits p := by
  rintro s ⟨c,h,k⟩
  apply f s
  intro l m
  apply Classical.byContradiction
  intro b
  apply (singleton c (.inr l) mark spare).mp (h.2.2 _ (.inr ⟨l,b,rfl⟩))
  apply blind h
  intro i a
  exact clash (c (.inl i,base)) _ _
    ((singleton c (.inl i) base mark).mp (h.2.2 _ (.inl ⟨i,rfl⟩)))
    ((singleton c (.inl i) base spare).mp (k i (m i a) _ rfl))

theorem binary_complete {p : Profile I} (d : Hereditary p) : sub p (ladder p).admits := by
  classical
  intro s ok
  let c : Code I History Bool := fun a => match a.2 with
    | base => false
    | mark => true
    | spare => decide (s a.1)
  refine ⟨foldWire c,⟨?_,fold_local c p,?_⟩,?_⟩
  · intro e x
    change foldWire c (e,x) ∈ [false,true]
    cases foldWire c (e,x) <;> simp
  · rintro q (⟨i,rfl⟩|⟨l,bad,rfl⟩)
    · exact ⟨_,List.mem_cons_self,Bool.false_ne_true⟩
    refine ⟨_,List.mem_cons_self,?_⟩
    intro eq
    have t : foldWire c (.inr l,spare) = true := eq.symm.trans (by simp [foldWire,c])
    simp [foldWire,c] at t
    exact bad (d _ _ t ok)
  rintro i m q rfl
  exact ⟨_,List.mem_cons_self,by simp [foldWire,c,m]⟩

theorem binary_representation (p : Profile I) :
    Hereditary p ∧ Finitary p ↔
      ∃ n : Network I (Wire I) History Bool, Binary n ∧ n.admits = p := by
  constructor
  · rintro ⟨d,f⟩
    exact ⟨ladder p,degree p,equal (binary_sound f) (binary_complete d)⟩
  rintro ⟨n,_,rfl⟩
  exact ⟨n.down,n.finite⟩

end Koto.Loom
