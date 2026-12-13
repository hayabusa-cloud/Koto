import Proof.Audit

/-! What happens if an installation saved the least reports for D
and later needs to compose arbitrary exchanges? A indexes just the
individually movable positions. The fixed input is the joint absence
bit of every position that never moves. -/
namespace Koto.ReportClosure
open ReportMenus ReportExchange
variable {A : Type} [DecidableEq A] {D : List A → Prop}

structure Policy (D : List A → Prop) (all : List A) : Prop where
  down : Down D
  today : D []
  each : ∀ i, D [i]
  covers : ∀ i, i ∈ all

structure State (A : Type) where
  bits : A → Bool
  fixed : Option Bool

variable {all : List A}

def put (v : A → Bool) (b : Bool) : Room A
  | none => b
  | some i => v i

def fill (s : State A) (b : Bool) := put s.bits (s.fixed.getD b)

def Cover (D : List A → Prop) (v : A → Bool) :=
  ∃ p, D p ∧ ∀ i, v i = true → i ∈ p

noncomputable def record (D : List A → Prop) (x : Room A) : State A := by
  classical
  let v := fun i => x (some i)
  exact ⟨v,if Cover D v then some (x none) else none⟩

omit [DecidableEq A] in
private theorem flag (x : Room A) : (archive D x).2 ↔
    x none = false ∧ Cover D (fun i => x (some i)) := by
  constructor
  · rintro ⟨p,h,e,k⟩
    exact ⟨e,p,h,fun i yes => Classical.byContradiction fun no => by simp [k i no] at yes⟩
  · rintro ⟨e,p,h,k⟩
    exact ⟨p,h,e,fun i no => Bool.eq_false_iff.mpr fun yes => no (k i yes)⟩

omit [DecidableEq A] in
private theorem unpack (x : Room A) : put (fun i => x (some i)) (x none) = x := by
  funext i
  cases i <;> rfl

omit [DecidableEq A] in
private theorem eq_archive (p : Policy D all) (v w : A → Bool) (a b : Bool) :
    archive D (put v a) = archive D (put w b) ↔ v = w ∧ (Cover D v → a = b) := by
  have same (v : A → Bool) (a : Bool) :
      (archive D (put v a)).1 = fun i => v i = true := by
    funext i
    simp [archive,p.each,put]
  rw [Prod.ext_iff,same,same,propext_iff,flag,flag]
  simp only [put]
  have fields : (fun i => v i = true) = (fun i => w i = true) ↔ v = w := by
    exact ⟨fun h => funext fun i => Bool.eq_iff_iff.mpr (congrFun h i).to_iff,by rintro rfl; rfl⟩
  rw [fields]
  by_cases e : v = w
  · subst w
    cases a <;> cases b <;> simp
  · simp [e]

omit [DecidableEq A] in
/-- The two completions enumerate exactly the fiber of the original
archive. If the hidden bit is known, they coincide. -/
theorem fiber (p : Policy D all) (x y : Room A) :
    archive D x = archive D y ↔ ∃ b, fill (record D x) b = y := by
  classical
  rw [← unpack x,← unpack y,eq_archive p]
  simp only [record,put,fill]
  by_cases h : Cover D (fun i => x (some i))
  · simp only [h,ite_true,true_implies,Option.getD_some,exists_const]
    constructor
    · rintro ⟨u,v⟩
      rw [u,v]
    · intro e
      exact ⟨funext fun i => congrFun e (some i),congrFun e none⟩
  · simp only [h,ite_false,false_implies,and_true,Option.getD_none]
    constructor
    · intro u
      exact ⟨y none,by rw [u]⟩
    · rintro ⟨_,e⟩
      exact funext fun i => congrFun e (some i)

def move (i : A) (x y : State A) : State A :=
  ⟨fun j => if j = i then y.bits j else x.bits j,x.fixed⟩

theorem exchange (i : A) (x y : State A) (a b : Bool) :
    mix (single i) (fill y b) (fill x a) = fill (move i x y) a := by
  funext j
  cases j <;> simp [mix,single,fill,move,put]

inductive Reach (D : List A → Prop) : State A → Prop where
  | start (x : Room A) : Reach D (record D x)
  | take {x y : State A} (i : A) : Reach D x → Reach D y → Reach D (move i x y)

def replace (xs : List A) (h d : State A) : State A :=
  xs.foldr (fun i r => move i r d) h

theorem replace_all (p : Policy D all) (h d : State A) :
    replace all h d = ⟨d.bits,h.fixed⟩ := by
  have fixed (xs : List A) : (replace xs h d).fixed = h.fixed := by
    induction xs <;> simp_all [replace,move]
  have bits (i : A) (xs : List A) (hi : i ∈ xs) : (replace xs h d).bits i = d.bits i := by
    induction xs with
    | nil => simp at hi
    | cons a xs ih =>
      change (move a (replace xs h d) d).bits i = _
      by_cases e : i = a
      · simp [move,e]
      · exact (ite_eq_right e).trans (ih ((List.mem_cons.mp hi).resolve_left e))
  have eq := funext fun i => bits i all (p.covers i)
  rw [← eq,← fixed all]

private theorem known (p : Policy D all) (b : Bool) :
    Reach D ⟨fun _ => false,some b⟩ := by
  have h : Cover D (fun _ => false) := ⟨[],p.today,by simp⟩
  simpa only [record,put,h,ite_true] using Reach.start (D := D) (put (fun _ => false) b)

theorem reach_iff (p : Policy D all) (s : State A) :
    Reach D s ↔ s.fixed ≠ none ∨ ¬D all := by
  classical
  constructor
  · intro r
    induction r with
    | start x =>
      by_cases h : D all
      · have c : Cover D (fun i => x (some i)) := ⟨all,h,fun i _ => p.covers i⟩
        simp [record,c]
      · exact .inr h
    | take _ _ _ ih _ => exact ih
  · intro ok
    obtain ⟨bits,f⟩ := s
    have seed : Reach D ⟨fun _ => false,f⟩ ∨ Reach D ⟨fun _ => true,f⟩ := by
      cases f with
      | some b => exact .inl (known p b)
      | none =>
        have no : ¬ D all := ok.resolve_left (fun h => h rfl)
        have n : ¬ Cover D (fun _ => true) := by
          rintro ⟨q,h,sub⟩
          exact no (p.down (fun {i} _ => sub i rfl) h)
        right
        simpa only [record,put,n,ite_false] using Reach.start (D := D) (put (fun _ => true) false)
    let d := record D (put bits false)
    have build (h : State A) (r : Reach D h) (l : List A) : Reach D (replace l h d) := by
      induction l with
      | nil => exact r
      | cons i _ ih => exact .take i ih (.start _)
    rcases seed with h|h <;> have e := build _ h all <;> rw [replace_all p] at e <;> exact e

/-- True denotes a safe postponement. Unknown means the two
completions disagree on the decision. -/
noncomputable def observe (s : State A) : Option Bool := by
  classical
  exact if ∀ i, s.bits i = false then s.fixed else some true

omit [DecidableEq A] in
theorem observe_iff (s : State A) (b : Bool) :
    observe s = some b ↔ ∀ a, (b = true ↔ ¬clear (fill s a)) := by
  classical
  have h (a : Bool) : clear (fill s a) ↔ (∀ i, s.bits i = false) ∧ s.fixed.getD a = false :=
    ⟨fun e => ⟨fun i => e (some i),e none⟩,fun e i => by cases i <;> simp [fill,put,e.1,e.2]⟩
  by_cases ok : ∀ i, s.bits i = false
  · simp only [observe,h,ok,implies_true,ite_true,true_and]
    rcases s.fixed with _|(_|_) <;> cases b <;> decide
  · cases b <;> simp [observe,h,ok]

private theorem donated (s : State A) (i : A) :
    observe (move i ⟨fun _ => false,some false⟩ s) = some (s.bits i) := by
  have h : (∀ j, (move i ⟨fun _ => false,some false⟩ s).bits j = false) ↔
      s.bits i = false := by
    refine ⟨fun u => by simpa [move] using u i,fun eq j => ?_⟩
    by_cases e : j = i <;> simp [move,e,eq]
  unfold observe
  split
  · rename_i t
    rw [h.mp t]
    rfl
  · rename_i t
    rw [show s.bits i = true by simpa using mt h.mpr t]

/-- Equality of implementations induces a congruence on the reachable
states. Every such relation preserving the three answers is diagonal. -/
theorem separate (p : Policy D all) (R : State A → State A → Prop)
    (refl : ∀ u, Reach D u → R u u)
    (read : ∀ x y, R x y → observe x = observe y)
    (step : ∀ i w x y z, R w x → R y z → R (move i w y) (move i x z))
    {s t} (same : R s t) : s = t := by
  let clearRoom : State A := ⟨fun _ => false,some false⟩
  have ready := refl clearRoom (known p false)
  have moving : s.bits = t.bits := by
    funext i
    have e := read _ _ (step i _ _ _ _ ready same)
    rw [donated,donated] at e
    exact Option.some.inj e
  have fixed : s.fixed = t.fixed := by
    have h (xs : List A) : R (replace xs s clearRoom) (replace xs t clearRoom) := by
      induction xs with
      | nil => exact same
      | cons i _ ih => exact step i _ _ _ _ ih ready
    have e := read _ _ (h all)
    rw [replace_all p,replace_all p] at e
    simpa [observe,clearRoom] using e
  cases s
  cases t
  simp only [State.mk.injEq]
  exact ⟨moving, fixed⟩

#koto_audit fiber
#koto_audit exchange
#koto_audit replace_all
#koto_audit reach_iff
#koto_audit observe_iff
#koto_audit separate

end Koto.ReportClosure
