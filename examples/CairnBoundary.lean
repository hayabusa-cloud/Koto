import CairnSwitch

namespace Koto.Cairn

variable {I W A E D H O : Type}

/-- A list records coincidences forced by information already lost. -/
def Closed (P : Stream I W A → Prop) :=
  ∀ a, (∀ l, holds (same a) l → ∃ d, P d ∧ holds (same d) l) → P a

theorem closed (n : Net I E W D H O) : Closed (n.Runs (A := A)) := by
  intro a h
  apply (n.empty a).mp
  apply n.finite.mpr
  intro l r
  classical
  let xs := l.filter (fun t => decide (same a t))
  obtain ⟨d,⟨c,u⟩,w⟩ := h xs (fun _ m => of_decide_eq_true (List.mem_filter.mp m).2)
  exact ⟨c,n.strengthen (fun t m => w t
    (List.mem_filter.mpr ⟨m.1,decide_eq_true m.2⟩)) u,fun _ m => m.2.elim⟩

namespace Bank

variable {b : Base W}

inductive Need (b : Base W) (P : Stream I W A → Prop) :
    Request I (Switch I b) W → Prop where
  | edge (e : Switch I b) : Need b P ⟨[],[e],e.y,e.r⟩
  | read (e : Switch I b) : Need b P ⟨[e.i],[e],e.x,e.y⟩
  | clause (ts : List (Tap I b)) (bad : ∀ a, P a → ¬ together a ts) :
      Need b P ⟨ts.filterMap Sum.getLeft?,ts.filterMap Sum.getRight?,b.s,b.t⟩

noncomputable def net (b : Base W) (P : Stream I W A → Prop) :
    Net I (Switch I b) W Bool Switch.View Empty where
  level _ := 0
  past _ := []
  before _ _ h := (List.not_mem_nil h).elim
  hear _ := []
  sense := Switch.sense
  menu _ := [false,true]
  need := Need b P
  expose := Empty.elim

variable {P : Stream I W A → Prop} {a : Stream I W A}

theorem sound (h : Closed P) (ok : (net b P).Runs a) : P a := by
  classical
  obtain ⟨f,_,loc,sinks⟩ := ok
  have force (e : Switch I b) (v : a e.i e.x = a e.i e.y) :
      f (e,b.s) = f (e,b.t) := by
    refine e.block (fun w => f (e,w)) (loc e _ _ e.tie (by simp [holds,ask,net])
      (by simp [EqualOn,net])) ?_ ?_
    · exact fun d => sinks _ (.edge e) (by simp [holds,ask]) (by simpa [EqualOn] using d)
    · exact fun d => sinks _ (.read e) (by simpa [holds,ask,same] using v)
        (by simpa [EqualOn] using d)
  apply h a
  intro l m
  obtain ⟨ts,g⟩ := orientList (A := A) b l
  have all := (g a).mpr m
  apply Classical.byContradiction
  intro bad
  refine sinks _ (.clause ts (fun d pd t => bad ⟨d,pd,(g d).mp t⟩)) (asking.mpr ?_) ?_
  · intro i u
    obtain ⟨t,r,e⟩ := List.mem_filterMap.mp u
    cases t with
    | inl j => cases Option.some.inj e; exact all _ r
    | inr => contradiction
  intro i u
  obtain ⟨t,r,e⟩ := List.mem_filterMap.mp u
  cases t with
  | inl => contradiction
  | inr j => cases Option.some.inj e; exact force _ (all _ r)

theorem realize (b : Base W) (h : P a) : (net b P).Runs a := by
  classical
  let bit (e : Switch I b) := decide (a e.i e.x = a e.i e.y)
  let f : Code (Switch I b) W Bool := fun p => Switch.signal (bit p.1) (p.1.sense p.2)
  refine ⟨f,(fun e x => by change f (e,x) ∈ [false,true]; cases f (e,x) <;> simp),?_,?_⟩
  · exact fun e _ _ eq _ _ => congrArg (Switch.signal (bit e)) eq
  intro r need v k
  cases need with
  | edge e => exact (e.send (bit e)).1 (k _ List.mem_cons_self)
  | read e =>
    have eq : a e.i e.x = a e.i e.y := asking.mp v _ List.mem_cons_self
    exact (e.send (bit e)).2.1 (decide_eq_true eq) (k _ List.mem_cons_self)
  | clause ts bad =>
    apply bad a h
    rintro (i|e) m
    · exact asking.mp v i (List.mem_filterMap.mpr ⟨_,m,rfl⟩)
    exact of_decide_eq_true ((e.send (bit e)).2.2
      (k e (List.mem_filterMap.mpr ⟨_,m,rfl⟩)))

/-- Both quantifiers keep the history type, the input ports, and the
actual input values fixed. Only the requests vary with the predicate. -/
theorem representation (b : Base W) (P : Stream I W A → Prop) :
    Closed P ↔ (net b P).Runs = P := by
  constructor
  · intro h
    exact funext fun a => propext ⟨sound h,realize b⟩
  intro h
  exact h ▸ closed (A := A) (net b P)

theorem flatten (b : Base W) (n : Net I E W D H O) :
    (net b (n.Runs (A := A))).Runs = n.Runs (A := A) :=
  (representation b _).mp (closed n)

end Bank
end Koto.Cairn
