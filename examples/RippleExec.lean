import RipplePorts

/-! Two directions of trace correspondence, including the returned
receipts. The target has no history, shared clock or credit protocol. -/
namespace Koto.RippleExec
open RippleCut RippleClock RippleClock.Event RipplePorts
variable {A V W R : Type} [DecidableEq A] (p : Program A V W R)
  {x y z : State A V W} {s t : Seen (Event A)} {e : Event A}
  {o : Option R} {es : List (Event A)} {os : List (Option R)}

theorem cursor (rel : Related p x s) (pc : rank e = x.pc (site e)) (a) :
    RippleCut.insert s e a ↔ rank a < increment x (site e) (site a) := by
  simp only [RippleCut.insert,rel.cursor,increment,put]
  by_cases h : site a = site e
  · rw [h,ite_eq_left rfl,← pc]
    have eq : rank a = rank e → a = e := by
      cases a <;> cases e <;> simp only [site,rank] at * <;>
        intro r <;> simp [h] <;> omega
    constructor
    · rintro (rfl|lt) <;> omega
    intro lt
    by_cases same : rank a = rank e
    · exact .inl (eq same)
    exact .inr (by omega)
  rw [ite_eq_right h,or_iff_right (fun eq => h (congrArg site eq))]

theorem fires (rel : Related p x s) (go : Ready (Dep p.src) s e) :
    ∃ y o, Step p x e y o := by
  have a := (ready p _ _ rel _).mpr go
  cases e with
  | post r i => exact ⟨_,_,.send _ _ a⟩
  | take r i =>
    obtain ⟨w,h⟩ := Option.isSome_iff_exists.mp a.2
    exact ⟨_,_,.recv _ _ _ a.1 h⟩

theorem preserve (rel : Related p x s) (st : Step p x e y o) :
    Ready (Dep p.src) s e ∧ Related p y (RippleCut.insert s e) ∧ o = reply p e := by
  cases st with
  | send r i pc =>
    have go := (ready p _ _ rel (post r i)).mp pc
    refine ⟨go,⟨extend rel.closed go,cursor p rel pc.symm,
      postMemory _ _ _ rel r i go pc,?_⟩,rfl⟩
    intro j
    by_cases h : j = i
    · subst j
      simp only [postAt,rel.state,increment,put,ite_true,pc]
      rw [show (2*r+1)/2 = 2*r/2 by omega]
    simp [postAt,increment,put,h,rel.state]
  | recv r i w pc cell =>
    have go := (ready p _ _ rel (take r i)).mp ⟨pc,Option.isSome_iff_exists.mpr ⟨w,cell⟩⟩
    obtain ⟨_,rfl⟩ := (readAt _ _ _ rel r i pc w).mp cell
    have val : x.localVal i = value p r i := by
      rw [rel.state,pc,show (2*r+1)/2 = r by omega]
    refine ⟨go,⟨extend rel.closed go,cursor p rel pc.symm,
      takeMemory _ _ _ rel _ _ _ go,?_⟩,by simp only [reply,result,val]⟩
    intro j
    by_cases h : j = i
    · subst j
      simp only [takeAt,increment,put,ite_true,val,pc]
      rw [show (2*r+1+1)/2 = r+1 by omega]
      rfl
    simp [takeAt,increment,put,h,rel.state]

theorem lower (rel : Related p x s) (run : Steps (Dep p.src) s es t) :
    ∃ out, Exec p x es out (es.map (reply p)) ∧ Related p out t := by
  induction run generalizing x with
  | nil => exact ⟨x,.nil _,rel⟩
  | cons go _ ih =>
    obtain ⟨y,o,st⟩ := fires p rel go
    obtain ⟨_,next,rfl⟩ := preserve p rel st
    obtain ⟨z,a,b⟩ := ih next
    exact ⟨z,.cons st a,b⟩

theorem reflect (rel : Related p x s) (ex : Exec p x es y os) :
    ∃ u, Steps (Dep p.src) s es u ∧ Related p y u ∧ os = es.map (reply p) := by
  induction ex generalizing s with
  | nil => exact ⟨_,.nil _,rel,rfl⟩
  | cons st _ ih =>
    obtain ⟨go,next,rfl⟩ := preserve p rel st
    obtain ⟨u,run,out,rfl⟩ := ih next
    exact ⟨u,.cons go run,out,rfl⟩


def Done (n : Nat) (y : State A V W) := ∀ i, y.pc i = 2*n

theorem stop (n : Nat) (rel : Related p y s) :
    Done n y ↔ s = before n := by
  constructor
  · intro h
    funext e
    apply propext
    rw [rel.cursor,h]
    cases e <;> simp only [rank,before] <;> omega
  rintro rfl i
  have lo := rel.cursor (post n i)
  simp only [before,rank,site] at lo
  cases n with
  | zero => omega
  | succ n =>
    have hi := rel.cursor (take n i)
    simp only [before,rank,site] at hi
    omega

theorem final (n : Nat) (rel : Related p y (before n)) :
    y.localVal = value p n ∧ ∀ i a, y.inbox i a = none := by
  have b := (stop p n rel).mpr rfl
  constructor
  · funext i
    rw [rel.state,b,show 2*n/2 = n by omega]
  intro i a
  cases h : y.inbox i a with
  | none => rfl
  | some w =>
    obtain ⟨r,⟨issued,live⟩,_⟩ := (rel.memory _ _ _).mp h
    exact False.elim (live issued)

/-- The continuation starts with this actual register file and inbox,
so the completion result does not require restarting the actors. -/
theorem progress (xs : List A) (all : ∀ i, i ∈ xs) (n : Nat)
    (prefixRun : Exec p (start p) es y os) (ok : ∀ i, y.pc i ≤ 2*n) :
    ∃ more z, Exec p y more z (more.map (reply p)) ∧ Done n z ∧
      z.localVal = value p n ∧ ∀ i a, z.inbox i a = none := by
  obtain ⟨t,_,rel,_⟩ := reflect p (initial p) prefixRun
  have sub : Sub t (before n) := by
    intro e h
    have a := (rel.cursor e).mp h
    have b := ok (site e)
    cases e <;> simp only [rank,before,site] at * <;> omega
  obtain ⟨more,steps⟩ := finish _ xs all n sub
  obtain ⟨u,run,done⟩ := lower p rel steps
  exact ⟨more,u,run,(stop p _ done).mpr rfl,final p n done⟩

theorem adequacy (xs : List A) (all : ∀ i, i ∈ xs) (nd : xs.Nodup)
    (n : Nat) (run : Exec p (start p) es y os) (done : Done n y) :
    es.length = 2*n*xs.length ∧ os = es.map (reply p) ∧
    y.localVal = value p n ∧ ∀ i a, y.inbox i a = none := by
  obtain ⟨t,steps,rel,receipts⟩ := reflect p (initial p) run
  obtain rfl := (stop p _ rel).mp done
  exact ⟨work _ xs all nd n steps,receipts,final p n rel⟩

end Koto.RippleExec
