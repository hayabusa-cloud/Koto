import SoundingSolve

namespace Koto.Sounding
open Facet Braid

variable {X Q R C S M N A E U : Type} {n : Nat} {g : Game X Q R}
  {d : Device X Q R} {a : Cut C S X} {f : S → M}

theorem changeView {S' : Type} {a' : Cut C S' X} {f' : S' → N}
    {convert : S → S'}
    (rel : ∀ c t x, a' c t x ↔ ∃ s, a c s x ∧ convert s = t)
    (same : ∀ s t, f s = f t ↔ f' (convert s) = f' (convert t)) :
    Works g n a f ↔ Works g n a' f' := by
  constructor
  · intro w c m
    by_cases k : ∃ s, f' (convert s) = m
    · obtain ⟨s,rfl⟩ := k
      apply (w c (f s)).smaller
      rintro x ⟨t,e,q⟩
      obtain ⟨u,l,rfl⟩ := (rel _ _ _).mp e
      exact ⟨u,l,(same _ _).mpr q⟩
    apply give
    refine ⟨false,?_⟩
    rintro x ⟨t,e,q⟩
    obtain ⟨u,_,rfl⟩ := (rel _ _ _).mp e
    exact (k ⟨u,q⟩).elim
  intro w c m
  by_cases k : ∃ s, f s = m
  · obtain ⟨s,rfl⟩ := k
    apply (w c (f' (convert s))).smaller
    rintro x ⟨t,e,q⟩
    exact ⟨convert t,(rel _ _ _).mpr ⟨t,e,rfl⟩,(same _ _).mp q⟩
  exact give ⟨false,fun _ ⟨s,_,l⟩ => (k ⟨s,l⟩).elim⟩

variable [BEq C] [BEq M] [BEq R]

def pool (rows : List (Entry C S X)) (f : S → M) (c : C) (m : M) :=
  rows.filterMap fun a =>
    if a.context == c && f a.localView == m then some a.active else none

def check (d : Device X Q R) (n : Nat) (rows : List (Entry C S X))
    (cs : Cover C) (ms : Cover M) (f : S → M) :=
  cs.items.all fun c => ms.items.all fun m =>
    (solve d n (pool rows f c m)).isSome

def program (d : Device X Q R) (n : Nat) (rows : List (Entry C S X))
    (f : S → M) (c : C) (m : M) :=
  (solve d n (pool rows f c m)).getD (.give false)

variable [LawfulBEq C] [LawfulBEq M] [LawfulBEq R]
  {rows : List (Entry C S X)} {cs : Cover C} {ms : Cover M}

omit [BEq R] [LawfulBEq R] in
theorem poolEq {c : C} {m : M} :
    (fun x => x ∈ pool rows f c m) = cell (tableCut rows) f c m := by
  funext x
  apply propext
  constructor
  · intro k
    obtain ⟨⟨i,t,y⟩,l,e⟩ := List.mem_filterMap.mp k
    simp at e
    obtain ⟨⟨rfl,q⟩,rfl⟩ := e
    exact ⟨t,l,q⟩
  rintro ⟨s,p,rfl⟩
  exact List.mem_filterMap.mpr ⟨⟨c,s,x⟩,p,by simp⟩

theorem checked (h : Implements d g) :
    check d n rows cs ms f = true ↔ Works g n (tableCut rows) f := by
  simp only [check,every,complete h,poolEq,Works]

theorem serves (h : Implements d g) (ok : check d n rows cs ms f = true) {c s x}
    (l : tableCut rows c s x) :
    Fits n (program d n rows f c (f s)) ∧ Safe g (program d n rows f c (f s)) x := by
  have t : (solve d n (pool rows f c (f s))).isSome = true :=
    every.mp (every.mp ok c) (f s)
  obtain ⟨p,k⟩ := Option.isSome_iff_exists.mp t
  obtain ⟨v,w⟩ := compiled h k
  rw [program,k]
  refine ⟨v,w x ?_⟩
  change (fun y => y ∈ pool rows f c (f s)) x
  rw [poolEq]
  exact ⟨s,l,rfl⟩

variable {source : Network A E} {take : A → Option (Entry C S X)}
  [BEq A] [LawfulBEq A]

theorem prefixCheck (h : Implements d g) :
    check d n (enumerate source take) cs ms f = true ↔
      Installed g n (relation source take) f := by
  rw [checked h,computed,install]

theorem active (h : Implements d g)
    (ok : check d n (enumerate source take) cs ms f = true) {p : A} {c s x}
    (l : Live (graph source) p) (e : take p = some ⟨c,s,x⟩) :
    let code := program d n (enumerate source take) f c (f s)
    Fits n code ∧ Safe g code x := by
  apply serves h ok
  rw [computed]
  exact ⟨p,l,e⟩

/-- A placement can change the meaning of probes, fee and deadline
and the actual response dynamics, including the permitted motion. -/
theorem select {dev : U → Device X Q R} {game : U → Game X Q R}
    (ok : ∀ i, Implements (dev i) (game i)) (menu : Cover U) (fee bound : U → Nat)
    (code : U → S → M) (takeAt : U → A → Option (Entry C S X)) :
    Optimal (fun i => Installed (game i) (bound i) (relation source (takeAt i)) (code i))
      fee (pick menu (fun i => check (dev i) (bound i)
        (enumerate source (takeAt i)) cs ms (code i)) fee) :=
  optimal menu fee fun i => prefixCheck (ok i)

end Koto.Sounding
