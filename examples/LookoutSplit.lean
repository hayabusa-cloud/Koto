import LookoutCost

/-! A compiler can replace its choice after every reply. The invariant
mentions only the set of still possible worlds. -/
namespace Koto.Lookout

variable {W I R Y Z : Type} {P B : W → Prop} {a : W → I → R} {f : W → Y}
  {w v : W} {i : I} {xs ys : List I}

variable {m : Machine I R Y}

theorem first (s : m.State) (diff : Varies B f)
    (all : ∀ t, B t → ∃ l, Run m (a t) s l (f t) ∧
      ∀ j, j ∈ l → Need P a f t j) : ∃ i, Split P a f B i := by
  obtain ⟨x,y,bx,by',d⟩ := diff
  obtain ⟨l,r,nx⟩ := all x bx
  clear nx
  induction l generalizing s with
  | nil =>
    obtain ⟨_,t,_⟩ := all y by'
    exact (d (r.replay t (by simp [Agree])).2).elim
  | cons i l ih =>
    cases r with
    | @ask _ _ k _ _ h u =>
      have step (t : W) (b : B t) : ∃ q, Run m (a t) (k (a t i)) q (f t) ∧
          ∀ j, j ∈ i::q → Need P a f t j := by
        obtain ⟨_,v,n⟩ := all t b
        cases v with
        | done e => rw [h] at e; contradiction
        | ask e v =>
          rw [h] at e
          cases e
          exact ⟨_,v,n⟩
      by_cases split : Varies B (fun t => a t i)
      · refine ⟨i,?_,split⟩
        intro t b
        obtain ⟨_,_,n⟩ := step t b
        exact n i (by simp)
      · refine ih _ ?_ u
        intro t b
        obtain ⟨q,v,n⟩ := step t b
        have eq : a x i = a t i := Classical.byContradiction fun ne => split ⟨x,t,bx,b,ne⟩
        rw [eq]
        exact ⟨q,v,fun j e => n j (List.mem_cons_of_mem _ e)⟩

theorem Exact.separate (ex : Exact P a f m) : Separable P a f := by
  intro D sub diff
  refine first (m:=m) m.start diff ?_
  intro u t
  obtain ⟨l,r,_,n⟩ := ex u (sub _ t)
  exact ⟨l,r,n⟩

def Law (P : W → Prop) (a : W → I → R) (f : W → Y) (B : W → Prop) :
    Y ⊕ I → Prop
  | .inl y => ∀ w, B w → y = f w
  | .inr i => Split P a f B i

theorem Separable.chooseMove (s : Separable P a f) (sub : ∀ w, B w → P w)
    (defaultResult : Y) : ∃ d, Law P a f B d := by
  by_cases h : Varies B f
  · obtain ⟨i,k⟩ := s B sub h
    exact ⟨.inr i,k⟩
  · by_cases e : ∃ u, B u
    · obtain ⟨u,t⟩ := e
      exact ⟨.inl (f u),fun v b => Classical.byContradiction fun d => h ⟨u,v,t,b,d⟩⟩
    · exact ⟨.inl defaultResult,fun u b => (e ⟨u,b⟩).elim⟩

/-- Beliefs can be lists of candidates, constraints, or complete logs.
The implementation need only establish these local conditions. -/
structure Controller (W I R Y S : Type) where
  start : S
  pool : S → W → Prop
  decide : S → Y ⊕ I
  learn : S → I → R → S

variable {S : Type} {c : Controller W I R Y S}

def Controller.emit (c : Controller W I R Y S) : Machine I R Y where
  State := S
  start := c.start
  step q := match c.decide q with
    | .inl y => .done y
    | .inr i => .ask i (c.learn q i)

structure Implements (P : W → Prop) (a : W → I → R) (f : W → Y)
    (c : Controller W I R Y S) : Prop where
  init : ∀ w, P w → c.pool c.start w
  valid : ∀ q w, c.pool q w → P w
  decide : ∀ q w, c.pool q w → Law P a f (c.pool q) (c.decide q)
  learn : ∀ q i r w, c.pool (c.learn q i r) w ↔ c.pool q w ∧ a w i = r

/-- While a world w remains possible, it suffices to carry any finite
budget containing all probes still able to split its pool. -/
def Budget (P : W → Prop) (a : W → I → R) (f : W → Y) (B : W → Prop)
    (w : W) (xs : List I) :=
  ∀ i, Need P a f w i → Varies B (fun u => a u i) → i ∈ xs

theorem execute (h : Implements P a f c) (n : Nat) (q : S) (b : c.pool q w)
    (unique : xs.Nodup) (fuel : Budget P a f (c.pool q) w xs) (le : xs.length ≤ n) :
    ∃ ys, Run c.emit (a w) q ys (f w) ∧ ys.Nodup ∧ ys ⊆ xs ∧
      ∀ i, i ∈ ys → Need P a f w i := by
  classical
  induction n using Nat.strongRecOn generalizing q xs with
  | ind n ih =>
    have good := h.decide q w b
    cases e : c.decide q with
    | inl y =>
      rw [e] at good
      exact ⟨[],.done (by simp [Controller.emit,e,good _ b]),by simp⟩
    | inr i =>
      rw [e] at good
      obtain ⟨need,d⟩ := (show Split P a f (c.pool q) i from good)
      have mem := fuel i (need _ b) d
      have bud : Budget P a f (c.pool (c.learn q i (a w i))) w (xs.erase i) := by
        rintro j fj ⟨u,v,pu,pv,ne⟩
        obtain ⟨u',eu⟩ := (h.learn ..).mp pu
        obtain ⟨v',ev⟩ := (h.learn ..).mp pv
        have neq : j ≠ i := by
          rintro rfl
          exact ne (eu.trans ev.symm)
        exact (List.mem_erase_of_ne neq).mpr (fuel j fj ⟨u,v,u',v',ne⟩)
      have lt : (xs.erase i).length < n := by
        rw [List.length_erase_of_mem mem]
        have pos := List.length_pos_of_mem mem
        omega
      obtain ⟨ys,r,nd,sub,n'⟩ := ih _ lt _ ((h.learn ..).mpr ⟨b,rfl⟩) (unique.erase i) bud (Nat.le_refl _)
      refine ⟨i::ys,.ask (k:=c.learn q i) (by simp [Controller.emit,e]) r,?_,?_,?_⟩
      · apply List.nodup_cons.mpr
        exact ⟨fun m => unique.not_mem_erase (sub m),nd⟩
      · exact List.cons_subset.mpr ⟨mem,sub.trans List.erase_subset⟩
      · intro j m
        rcases List.mem_cons.mp m with rfl | t
        · exact need _ b
        · exact n' _ t

theorem uniqueCover (xs : List I) : ∃ ys, xs ⊆ ys ∧ ys.Nodup := by
  classical
  induction xs with
  | nil => exact ⟨[],by simp⟩
  | cons i xs ih =>
    obtain ⟨ys,sub,d⟩ := ih
    by_cases m : i ∈ ys
    · exact ⟨ys,List.cons_subset.mpr ⟨m,sub⟩,d⟩
    · exact ⟨i::ys,List.cons_subset_cons _ sub,List.nodup_cons.mpr ⟨m,d⟩⟩

theorem Implements.exact (h : Implements P a f c) (l : Local P a f) :
    Exact P a f c.emit := by
  intro u p
  obtain ⟨xs,t⟩ := l u p
  obtain ⟨ys,sub,d⟩ := uniqueCover xs
  obtain ⟨zs,r,nd,_,e⟩ := execute h ys.length _ (h.init _ p) d
    (fun i b _ => sub (b _ t)) (Nat.le_refl _)
  exact ⟨zs,r,nd,e⟩

abbrev Pool (P : W → Prop) := { D : W → Prop // ∀ u, D u → P u }

def policy (P : W → Prop) (a : W → I → R) (pick : Pool P → Y ⊕ I) :
    Controller W I R Y (Pool P) where
  start := ⟨P,fun _ t => t⟩
  pool q := q.val
  decide := pick
  learn q i r := ⟨fun u => q.val u ∧ a u i = r,fun _ t => q.property _ t.1⟩

theorem replace {V : Type} (pick : V → Pool P → Y ⊕ I)
    (sound : ∀ v q, Law P a f q.val (pick v q)) (route : Pool P → V) (l : Local P a f) :
    Best P a f (policy P a fun q => pick (route q) q).emit := by
  apply Exact.best
  apply Implements.exact _ l
  exact ⟨fun _ t => t,fun q => q.property,fun q _ _ => sound (route q) q,
    fun _ _ _ _ => Iff.rfl⟩

theorem synthesize (y : Y) :
    (∃ m, Best P a f m) ↔ Local P a f ∧ Test P a f := by
  constructor
  · rintro ⟨m,b⟩
    exact ⟨b.1.localInfo,(least.mp b).separate.test⟩
  · rintro ⟨l,s⟩
    have ok (q : Pool P) := (s.lift l).chooseMove q.property y
    exact ⟨_,replace (fun (_ : Unit) q => (ok q).choose)
      (fun _ q => (ok q).choose_spec) (fun _ => ()) l⟩

end Koto.Lookout
