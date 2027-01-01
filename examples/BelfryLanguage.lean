import BelfryUniform

/-! How expressive is the cost of private observation? A single
Boolean answer rule, with at most one eligible extra bit on any
address, realizes every family of finite resource clauses. -/
namespace Koto.Belfry
variable {F X E : Type}

def fixed (f : X → E) : View F X E where
  key _ := f
  apart x y l := f x = f y ∧ l = []
  law _ _ _ := ⟨fun u => ⟨[],⟨u,rfl⟩,by simp [misses]⟩,fun ⟨_,h,_⟩ => h.1⟩

noncomputable def splitView (l : E → List F) : View F (E × Bool) (E × Bool) := by
  classical
  exact {
    key := fun p x => (x.1,if misses p (l x.1) then false else x.2)
    apart := fun x y t => x.1 = y.1 ∧ t = if x.2 = y.2 then [] else l x.1
    law := by
      rintro p ⟨e,b⟩ ⟨j,d⟩
      by_cases eq : e = j
      · subst j
        by_cases m : misses p (l e) <;> by_cases u : b = d <;>
          simp [m,u,show misses p [] by simp [misses]]
      simp [eq] }

namespace Language

inductive Gate (c : Clauses F) where
  | first
  | join (a : F) (l : List F)
  | last (l : List F) (h : c l)

variable {c : Clauses F}

def guard : Gate c → List F
  | .join a _ => [a]
  | _ => []

def odd : List F → Bool
  | [] => false
  | _::l => !odd l

def endpoint : Gate c → Bool → Sum Bool (List F)
  | .first, false => .inl true
  | .first, true => .inr []
  | .join _ l, false => .inr l
  | .join a l, true => .inr (a::l)
  | .last l _, false => .inr l
  | .last l _, true => .inl (odd l)

noncomputable def scene (c : Clauses F) :
    Scene F (Gate c × Bool) (List F) (List F) (Gate c × Bool) Bool :=
  ⟨fun x => endpoint x.1 x.2, fixed id, splitView guard, Prod.snd, fun _ => []⟩

def separated (c : Clauses F) (p : Policy F) (f : List F → Bool) :=
  ∀ g : Gate c, misses p (guard g) →
    value f (endpoint g false) ≠ value f (endpoint g true)

theorem tests (p : Policy F) (f : List F → Bool) :
    (scene c).Valid p f ↔ separated c p f := by
  classical
  constructor
  · intro h e u k
    have eq : (scene c).read.key p (e,false) = (scene c).read.key p (e,true) := by
      simp [scene,splitView,u]
    have v : false = true := h.2 (e,false) (e,true)
      (by simp [Scene.live,scene,misses]) (by simp [Scene.live,scene,misses]) eq k
    contradiction
  intro h
  constructor
  · simp [scene,fixed]
  rintro ⟨x,a⟩ ⟨y,b⟩ _ _ u e
  have xy : x = y := congrArg Prod.fst u
  subst y
  by_cases m : misses p (guard x)
  · change a = b
    cases a <;> cases b
    · rfl
    · exact (h x m e).elim
    · exact (h x m e.symm).elim
    rfl
  have z := congrArg Prod.snd u
  simpa [scene,splitView,m] using z

theorem necessary {p : Policy F} {f : List F → Bool} (ok : separated c p f) :
    meets p c := by
  have same (l : List F) : misses p l → f l = odd l := by
    induction l with
    | nil =>
      intro _
      have h : true ≠ f [] := ok .first (by simp [guard,misses])
      cases e : f [] <;> simp_all [odd]
    | cons a l ih =>
      intro u
      have h : f l ≠ f (a::l) := ok (.join a l) (by simpa [guard,misses] using u a List.mem_cons_self)
      have v := ih (fun x m => u x (List.mem_cons_of_mem _ m))
      rw [odd,← v]
      revert h
      cases f l <;> cases f (a::l) <;> decide
  intro l d
  apply Classical.byContradiction
  intro no
  exact ok (.last l d) (by simp [guard,misses]) (same l (fun a u v => no ⟨a,u,v⟩))

theorem sufficient {p : Policy F} (ok : meets p c) : ∃ f, separated c p f := by
  classical
  let f := fun l => if misses p l then odd l else !odd l
  refine ⟨f,?_⟩
  intro e u
  cases e with
  | first => simp [value,endpoint,f,misses,odd]
  | join a l =>
    have r : misses p (a::l) ↔ misses p l := by
      simp [guard,misses] at u
      simp [misses,u]
    by_cases h : misses p l <;> simp [value,endpoint,f,r,h,odd]
  | last l v =>
    obtain ⟨a,x,y⟩ := ok _ v
    have m : ¬misses p l := fun z => z a x y
    simp [value,endpoint,f,m]

theorem universal (c : Clauses F) (p : Policy F) :
    (scene c).feasible p ↔ meets p c := by
  rw [Scene.localize]
  constructor
  · rintro ⟨f,h⟩
    exact necessary ((tests p f).mp h)
  intro h
  obtain ⟨f,v⟩ := sufficient h
  exact ⟨f,(tests _ _).mpr v⟩

theorem characterization (P : Policy F → Prop) :
    (∃ c, ∀ p, (scene c).feasible p ↔ P p) ↔
    ∀ p, ¬P p → ∃ l, misses p l ∧ ∀ q, misses q l → ¬P q := by
  classical
  constructor
  · rintro ⟨c,h⟩ p n
    apply Classical.byContradiction
    intro no
    apply n
    apply (h p).mp
    apply (universal _ _).mpr
    intro l u
    apply Classical.byContradiction
    intro m
    apply no
    refine ⟨l,fun a i j => m ⟨a,i,j⟩,?_⟩
    intro q x v
    obtain ⟨a,i,j⟩ := (universal c q).mp ((h q).mpr v) l u
    exact x a i j
  intro law
  refine ⟨fun l => ∀ q, misses q l → ¬ P q,fun p => ?_⟩
  rw [universal]
  constructor
  · intro h
    apply Classical.byContradiction
    intro n
    obtain ⟨l,r,t⟩ := law p n
    obtain ⟨a,i,j⟩ := h _ t
    exact r a i j
  intro h l t
  exact Classical.byContradiction fun n => t p (fun a i j => n ⟨a,i,j⟩) h

end Language
end Koto.Belfry
