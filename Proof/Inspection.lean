import Proof.Realizability

/-! A deterministic worker can answer an observation after internal work
    precisely when every successful test survives the loss of the current
    instruction, possibly by becoming available again later. -/
namespace Koto.Observation.Inspection

variable {X E Q : Type} {S : Machine X E} {x u v z : X} {es : List E} {e : E}

/-- An event enabled alongside an internal step can be taken in either
    order. No requirement is made about two different events. -/
structure Commutes (S : Machine X E) : Prop where
  unique : ∀ {x u v}, S.silent x u → S.silent x v → u = v
  next : Deterministic S.act
  square : ∀ {x u e v}, S.silent x u → S.act x e v →
    ∃ w, S.act u e w ∧ S.silent v w

def Later (S : Machine X E) (x y : X) := ∃ n, Delay S x n y

theorem Later.trans (a : Later S x u) (b : Later S u v) : Later S x v := by
  obtain ⟨_,p⟩ := a
  induction p with
  | nil => exact b
  | cons step _ ih =>
    obtain ⟨_,tail⟩ := ih b
    exact ⟨_,.cons step tail⟩

private theorem fork (d : Commutes S) (p : Later S x u) (q : Later S x v) :
    Later S u v ∨ Later S v u := by
  obtain ⟨_,run⟩ := p
  induction run with
  | nil => exact .inl q
  | cons step tail ih =>
    obtain ⟨_,b⟩ := q
    cases b with
    | nil => exact .inr ⟨_,.cons step tail⟩
    | cons other rest =>
      cases d.unique step other
      exact ih ⟨_,rest⟩

theorem follow (d : Commutes S) (path : Later S x u)
    (a : S.act x e v) : ∃ w, S.act u e w ∧ Later S v w := by
  obtain ⟨_,p⟩ := path
  induction p generalizing v with
  | nil => exact ⟨_,a,0,.nil⟩
  | cons step _ ih =>
    obtain ⟨_,b,h⟩ := d.square step a
    obtain ⟨_,c,_,tail⟩ := ih b
    exact ⟨_,c,_,.cons h tail⟩

private theorem split (cut : Cut S x (es ++ [e]) v) :
    ∃ u w, Cut S x es u ∧ S.act u e w ∧ Later S w v := by
  generalize eq : es ++ [e] = xs at cut
  induction cut with
  | start => simp at eq
  | silent _ step ih =>
    obtain ⟨_,_,p,a,q⟩ := ih eq
    exact ⟨_,_,p,a,q.trans ⟨1,.cons step .nil⟩⟩
  | event p a =>
    simp at eq
    obtain ⟨rfl,rfl⟩ := eq
    exact ⟨_,_,p,a,0,.nil⟩

private theorem empty (cut : Cut S x [] v) : Later S x v := by
  generalize eq : ([] : List E) = xs at cut
  induction cut with
  | start => exact ⟨0,.nil⟩
  | silent _ step ih => exact (ih eq).trans ⟨1,.cons step .nil⟩
  | event => simp at eq

/-- Trailing internal work accounts for the entire ambiguity of a cut.
    This holds even on nonterminating executions. -/
theorem chain (d : Commutes S) (a : Cut S x es u) (b : Cut S x es v) :
    Later S u v ∨ Later S v u := by
  induction a generalizing v with
  | start => exact .inl (empty b)
  | silent _ step ih =>
    rcases ih b with p | p
    · exact fork d ⟨1,.cons step .nil⟩ p
    · exact .inr (p.trans ⟨1,.cons step .nil⟩)
  | event _ act ih =>
    obtain ⟨_,_,prev,other,tail⟩ := split b
    rcases ih prev with p | p
    · obtain ⟨_,a',q⟩ := follow d p act
      cases d.next a' other
      exact .inl (q.trans tail)
    · obtain ⟨_,a',q⟩ := follow d p other
      cases d.next a' act
      exact fork d q tail

/-- A probe witnesses a true predicate and consumes nothing. A client
    wanting both answers can ask for a predicate or its complement. -/
def observe (S : Machine X E) (test : Q → X → Prop) : Machine X (E ⊕ Q) :=
  ⟨S.silent, fun a c b => match c with
    | .inl e => S.act a e b
    | .inr q => test q a ∧ a = b⟩

variable {test : Q → X → Prop} {cs : List (E ⊕ Q)}

def commands (cs : List (E ⊕ Q)) := cs.filterMap Sum.getLeft?

theorem forget (cut : Cut (observe S test) x cs u) :
    Cut S x (commands cs) u := by
  induction cut with
  | start => exact .start
  | silent _ h ih => exact .silent ih h
  | @event _ _ c _ _ step ih =>
    cases c with
    | inl e => simpa [commands] using ih.event (e := e) step
    | inr q =>
      obtain ⟨_,rfl⟩ := (show test q _ ∧ _ = _ from step)
      rw [commands,List.filterMap_append]
      change Cut S x (_ ++ []) _
      rw [List.append_nil]
      exact ih

theorem include_cut (cut : Cut S x es u) :
    Cut (observe S test) x (es.map .inl) u := by
  induction cut with
  | start => exact .start
  | silent _ step ih => exact .silent ih step
  | @event _ _ e _ _ step ih =>
    rw [List.map_append]
    exact .event ih step

def Recovers (S : Machine X E) (test : Q → X → Prop) (x : X) :=
  ∀ {es u v q}, Cut S x es u → S.silent u v → test q u → ∃ z, Later S v z ∧ test q z

def Bounded (S : Machine X E) (x : X) (k : Nat) :=
  ∀ {es u i v}, Cut S x es u → Delay S u i v → i ≤ k

private theorem lift_test (path : Later S x u) (ok : test q u) :
    Weak (observe S test) x (.inr q) u := by
  obtain ⟨_,a⟩ := path
  induction a with
  | nil => exact .act ⟨ok,rfl⟩
  | cons step _ ih => exact .silent step (ih ok)

private theorem read_test (run : Weak (observe S test) x (.inr q) u) :
    Later S x u ∧ test q u := by
  generalize eq : (Sum.inr q : E ⊕ Q) = e at run
  induction run with
  | act a =>
    cases eq
    obtain ⟨ok,rfl⟩ := (show test q _ ∧ _ = _ from a)
    exact ⟨⟨0,.nil⟩,ok⟩
  | silent h _ ih =>
    obtain ⟨⟨_,p⟩,ok⟩ := ih eq
    exact ⟨⟨_,.cons h p⟩,ok⟩

private theorem persist (d : Commutes S) (obs : Recovers S test x)
    (cut : Cut S x es u) (h : S.silent u v)
    (offer : Weak (observe S test) u c z) : ∃ w, Weak (observe S test) v c w := by
  cases offer with
  | silent step tail =>
    cases d.unique h step
    exact ⟨_,tail⟩
  | act a =>
    cases c with
    | inl e =>
      obtain ⟨_,next,_⟩ := d.square (e := e) h a
      exact ⟨_,.act next⟩
    | inr q =>
      obtain ⟨_,path,ok⟩ := obs (q := q) cut h (show test q u ∧ u = z from a).1
      exact ⟨_,lift_test path ok⟩

private theorem along (d : Commutes S) (obs : Recovers S test x)
    (cut : Cut S x es u) (path : Later S u v)
    (offer : ∃ w, Weak (observe S test) u c w) : ∃ w, Weak (observe S test) v c w := by
  obtain ⟨_,p⟩ := path
  induction p with
  | nil => exact offer
  | cons step _ ih =>
    obtain ⟨_,a⟩ := offer
    exact ih (cut.silent step) (persist d obs cut step a)

private theorem before (path : Later S u v) (a : Weak (observe S test) v c z) :
    Weak (observe S test) u c z := by
  obtain ⟨_,p⟩ := path
  induction p with
  | nil => exact a
  | cons step _ ih => exact .silent step (ih a)

theorem uniform_iff (d : Commutes S) :
    (∀ {cs u v e}, Cut (observe S test) x cs u → Cut (observe S test) x cs v →
      (∃ z, Weak (observe S test) u e z) → ∃ z, Weak (observe S test) v e z) ↔
    Recovers S test x := by
  constructor
  · intro all es u v q cut step atU
    have here := include_cut (test := test) cut
    obtain ⟨w,a⟩ := all (e := .inr q) here (here.silent step) ⟨u,.act ⟨atU,rfl⟩⟩
    exact ⟨w,read_test a⟩
  · intro h cs u v e a b offer
    rcases chain d (forget a) (forget b) with p | p
    · exact along d h (forget a) p offer
    obtain ⟨_,w⟩ := offer
    exact ⟨_,before p w⟩

private theorem same_delay {T : Machine X Q} (eq : S.silent = T.silent)
    (p : Delay S x n u) : Delay T x n u := by
  induction p with
  | nil => exact .nil
  | cons h _ ih => exact .cons (by rw [←eq]; exact h) ih

/-- Rank and probe stability are checked on the underlying machine.
    Only the representation of futures needs the enlarged alphabet. -/
theorem implementation_iff (d : Commutes S) :
    Realizable (observe S test) x Y k ↔
      Bounded S x k ∧ Recovers S test x ∧ Covers (observe S test) x Y := by
  rw [realizable_iff]
  constructor
  · rintro ⟨locality,names⟩
    exact ⟨fun cut delay => locality.bound (include_cut cut) (same_delay (S := S) (T := observe S test) rfl delay),
      (uniform_iff (x := x) (test := test) d).mp locality.uniform,names⟩
  · rintro ⟨bound,obs,names⟩
    exact ⟨⟨fun cut delay => bound (forget cut) (same_delay (S := observe S test) (T := S) rfl delay),
      (uniform_iff (x := x) (test := test) d).mpr obs⟩,names⟩

def Stable (S : Machine X E) (z : X) := ∀ w, ¬ S.silent z w

private theorem stop (limit : ∀ {i v}, Delay S u i v → i ≤ k) :
    ∃ z, Later S u z ∧ Stable S z := by
  classical
  induction k generalizing u with
  | zero =>
    exact ⟨_,⟨_,.nil⟩,fun w step => Nat.not_succ_le_zero _ (limit (.cons step .nil))⟩
  | succ n ih =>
    by_cases h : ∃ v, S.silent u v
    · obtain ⟨v,step⟩ := h
      obtain ⟨_,⟨_,p⟩,last⟩ := ih (u := v) (fun d => Nat.le_of_succ_le_succ (limit (.cons step d)))
      exact ⟨_,⟨_,.cons step p⟩,last⟩
    · exact ⟨_,⟨_,.nil⟩,fun w s => h ⟨w,s⟩⟩

private theorem final_test (d : Commutes S) (obs : Recovers S test x)
    (cut : Cut S x es u) (p : Later S u z) (last : Stable S z) (ok : test q u) : test q z := by
  obtain ⟨w,run⟩ := along (c := .inr q) d obs cut p ⟨u,.act ⟨ok,rfl⟩⟩
  obtain ⟨⟨_,tail⟩,holds⟩ := read_test run
  cases tail with
  | nil => exact holds
  | cons step => exact (last _ step).elim

/-- A bounded worker may postpone a positive answer until quiescence.
    Missing answers matter only when the client tests them too. -/
theorem normal_iff (d : Commutes S) (bound : Bounded S x k) :
    Recovers S test x ↔
    ∀ {es u z q}, Cut S x es u → Later S u z → Stable S z → test q u → test q z := by
  refine ⟨fun h {_ _ _ _} cut p last ok => final_test (test := test) d h cut p last ok,?_⟩
  intro h es u v q cut step ok
  obtain ⟨z,p,last⟩ := stop (bound (cut.silent step))
  exact ⟨z,p,h cut (Later.trans ⟨1,.cons step .nil⟩ p) last ok⟩

def exactRead (read : X → Q) (q : Q) (x : X) := read x = q

/-- Exact total reads give a stronger constraint. Every erased edge
    must preserve the answer at both of its endpoints. -/
theorem exact_iff (d : Commutes S) (bound : Bounded S x k) (read : X → Q) :
    Recovers S (exactRead read) x ↔
    ∀ {es u v}, Cut S x es u → S.silent u v → read u = read v := by
  constructor
  · intro h es u v cut step
    obtain ⟨z,p,last⟩ := stop (bound (cut.silent step))
    have a : read z = read u :=
      final_test (test := exactRead read) (q := read u) d h cut (Later.trans ⟨1,.cons step .nil⟩ p) last rfl
    have b : read z = read v := final_test (test := exactRead read) (q := read v) d h (cut.silent step) p last rfl
    exact a.symm.trans b
  · intro h es u v q cut step eq
    exact ⟨v,⟨0,.nil⟩,(h cut step).symm.trans eq⟩

theorem read_iff (d : Commutes S) (read : X → Q) :
    Realizable (observe S (exactRead read)) x Y k ↔
      Bounded S x k ∧ (∀ {es u v}, Cut S x es u → S.silent u v → read u = read v) ∧
        Covers (observe S (exactRead read)) x Y := by
  rw [implementation_iff d]
  exact and_congr_right fun bound => and_congr_left' (exact_iff d bound read)

end Koto.Observation.Inspection
