import TackDelta

/-! A single ordering tests every interleaving, including independent
per-instruction choices of installation. -/
namespace Koto.TackSpan
open RippleClock RippleClock.Event RippleCut RipplePorts RippleExec TackDelta
variable {A V W R : Type} [DecidableEq A] (p q : Program A V W R)

abbrev Cut (A : Type) := Seen (Event A)
def Agree (l u : Cut A) := ∀ e, u e → ¬ l e → effect p e = effect q e

/-- An identical store and reply after each individual instruction. -/
inductive Together : State A V W → List (Event A) → Prop where
  | nil (x) : Together x []
  | cons {x y e es o} : Step p x e y o → Step q x e y o → Together y es →
      Together x (e::es)

/-- Any local choice, including choices that change between two actions. -/
inductive Mixed : State A V W → List (Event A) → State A V W → List (Option R) → Prop where
  | nil (x) : Mixed x [] x []
  | cons {x y z e es o os} : (Step p x e y o ∨ Step q x e y o) →
      Mixed y es z os → Mixed x (e::es) z (o::os)

variable {x y z : State A V W} {l u t : Cut A} {es : List (Event A)} {os : List (Option R)}

theorem unique (a : Related p x l) (b : Related p y l) : x = y := by
  have pc : x.pc = y.pc := by
    funext i
    have both (r : Nat) : r < x.pc i ↔ r < y.pc i := by
      by_cases h : r%2 = 0
      · have e := (a.cursor (post (r/2) i)).symm.trans (b.cursor _)
        simp only [rank,site] at e
        rwa [show r = 2*(r/2) by omega]
      have e := (a.cursor (take (r/2) i)).symm.trans (b.cursor _)
      simp only [rank,site] at e
      rwa [show r = 2*(r/2)+1 by omega]
    have := both (x.pc i)
    have := both (y.pc i)
    omega
  have reg : x.localVal = y.localVal := by
    funext i
    rw [a.state,b.state,pc]
  have cells : x.inbox = y.inbox := by
    funext i j
    have iff (w) := (a.memory i j w).trans (b.memory i j w).symm
    cases hx : x.inbox i j with
    | some w => exact ((iff w).mp hx).symm
    | none =>
      cases hy : y.inbox i j with
      | none => rfl
      | some w => exact hx.symm.trans ((iff w).mpr hy)
  cases x; cases y
  simp_all only

omit [DecidableEq A] in
theorem sub {d : Edge (Event A)} (path : Steps d l es u) : Sub l u := by
  induction path with
  | nil => exact fun _ h => h
  | cons _ _ ih => exact fun e h => ih e (.inr h)

theorem inspect (a : Related p x l) (b : Related q x l)
    (run : Together p q x es) : ∀ e ∈ es, effect p e = effect q e := by
  induction run generalizing l with
  | nil => simp
  | cons left right _ ih =>
    intro e h
    rcases List.mem_cons.mp h with rfl | m
    · exact necessary p q a b left right
    exact ih (preserve _ a left).2.1 (preserve _ b right).2.1 e m

theorem simulate (a : Related p x l) (b : Related q x l)
    (run : Exec p x es y os) (eq : ∀ e ∈ es, effect p e = effect q e) :
    Together p q x es ∧ Exec q x es y os := by
  induction run generalizing l with
  | nil => exact ⟨.nil _,.nil _⟩
  | cons step _ ih =>
    have other := copy _ _ a b (eq _ List.mem_cons_self) step
    obtain ⟨one,two⟩ := ih (preserve p a step).2.1 (preserve q b other).2.1
      (fun e h => eq e (List.mem_cons_of_mem _ h))
    exact ⟨.cons step other one,.cons other two⟩

theorem mixed (a : Related p x l) (b : Related q x l)
    (run : Mixed p q x es y os) (eq : ∀ e ∈ es, effect p e = effect q e) :
    Exec p x es y os ∧ Exec q x es y os := by
  induction run generalizing l with
  | nil => exact ⟨.nil _,.nil _⟩
  | @cons x y z e es o os step _ ih =>
    have here := eq _ List.mem_cons_self
    have both : Step p x e y o ∧ Step q x e y o :=
      step.elim (fun h => ⟨h,copy _ _ a b here h⟩) (fun h => ⟨copy _ _ b a here.symm h,h⟩)
    obtain ⟨left,right⟩ := ih (preserve p a both.1).2.1 (preserve q b both.2).2.1
      (fun e h => eq e (List.mem_cons_of_mem _ h))
    exact ⟨.cons both.1 left,.cons both.2 right⟩

theorem oneOrder (a : Related p x l) (b : Related q x l)
    (path : Steps (Dep p.src) l es u) :
    Together p q x es ↔ Agree p q l u := by
  constructor
  · intro t e h g
    exact inspect p q a b t e ((items path e).mpr ⟨h,g⟩)
  intro eq
  obtain ⟨_,run,_⟩ := lower p a path
  exact (simulate _ _ a b run (fun e m => And.elim (eq e) ((items path e).mp m))).1


/-- Can the installer accept every intermediate store, preserving the
receipts already returned in this interval? -/
def Robust (l u : Cut A) :=
  ∀ es t, Steps (Dep p.src) l es t → Sub t u →
    es.map (reply p) = es.map (reply q) ∧
    ∀ y, Related p y t → Related q y t

theorem transfer (a : Related p x l) (b : Related q x l)
    (agree : Agree p q l u) : Robust p q l u := by
  intro es t path le
  have eq (e) (m : e ∈ es) : effect p e = effect q e := by
    obtain ⟨h,g⟩ := (items path e).mp m
    exact agree e (le e h) g
  refine ⟨List.map_congr_left fun e m => output _ _ (eq e m),?_⟩
  intro y rel
  obtain ⟨z,run,rz⟩ := lower p a path
  have same := (simulate _ _ a b run eq).2
  obtain ⟨v,_,qz,_⟩ := reflect q b same
  have et : v = t := by
    funext e
    exact propext ((qz.cursor e).trans (rz.cursor e).symm)
  rw [unique p rel rz,← et]
  exact qz

theorem forcedPath (a : Related p x l) (b : Related q x l)
    (path : Steps (Dep p.src) l es u) (ok : Robust p q l u) :
    Together p q x es := by
  induction path generalizing x with
  | nil => exact .nil x
  | @cons l es u e go rest ih =>
    let t := RippleCut.insert l e
    have head : Steps (Dep p.src) l [e] t := .cons go (.nil _)
    obtain ⟨out,next⟩ := ok [e] t head (sub rest)
    obtain ⟨y,o,left⟩ := fires p a go
    obtain ⟨_,rel,word⟩ := preserve p a left
    have other := next y rel
    have readyQ : Ready (Dep q.src) l e := by
      refine ⟨go.1,fun f edge => ?_⟩
      rcases other.closed f e (.inl rfl) edge with eq|seen
      · subst f
        exact False.elim (Nat.lt_irrefl _ (strict _ _ _ edge))
      exact seen
    obtain ⟨z,v,right⟩ := fires q b readyQ
    obtain ⟨_,rz,h⟩ := preserve q b right
    have replyEq : reply p e = reply q e := List.cons.inj out |>.1
    have same := unique q rz other
    have eq := h.trans (word.trans replyEq).symm
    rw [same,eq] at right
    refine .cons left right (ih rel other ?_)
    intro fs t' path le
    obtain ⟨votes,endRel⟩ := ok _ _ (.cons go path) le
    exact ⟨(List.cons.inj votes).2,endRel⟩

theorem exact (a : Related p x l) (path : Steps (Dep p.src) l es u) :
    Robust p q l u ↔ Related q x l ∧ Agree p q l u := by
  constructor
  · intro ok
    have b := (ok [] l (.nil _) (sub path)).2 x a
    exact ⟨b,(oneOrder _ _ a b path).mp (forcedPath _ _ a b path ok)⟩
  rintro ⟨b,agree⟩
  exact transfer p q a b agree

end Koto.TackSpan
