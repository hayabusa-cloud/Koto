import MosaicLanguage

/-! A public outcome is the selected destination and the verdict. The
capacity records a declared alphabet size. The letter itself is private.
Only a change of site must carry an independently resumable continuation. -/
namespace Koto.Pilot
open Mosaic
variable {S H : Type} {n k : Nat}

structure Mark (k : Nat) where
  dst : Fin k
  bit : Bool
  width : Nat
deriving DecidableEq

abbrev Goal (k : Nat) := List (Mark k) → Prop

structure Offer (S : Type) (k : Nat) where
  dest : S → Fin k
  size : Fin k → Nat
  send : S → Nat

def width (src dst : Fin k) (card : Nat) := if src = dst then 0 else card

def mark (src dst : Fin k) (bit : Bool) (card : Nat) : Mark k :=
  ⟨dst,bit,width src dst card⟩

def following (f : Move S n) (P : S → Prop) (pick : S → Fin k)
    (d : Fin k) (v : Bool) (y : S) :=
  ∃ q, P q ∧ pick q = d ∧ ∃ a, f q a = (v,y)

def Lawful (b : Block S n) (P : S → Prop) (home : Fin k) (o : Offer S k) :=
  (∀ q, P q → home ≠ o.dest q → o.send q < o.size (o.dest q)) ∧
  ∀ q, P q → ∀ r, P r → home ≠ o.dest q → o.dest q = o.dest r →
    o.send q = o.send r → Agree b q r

/-- The common transcript selects a prescription. A private state selects
the destination. Only then can an arbitrary next action arrive. Future
prescriptions may still use hidden history after a move. This is a
relaxation for lower bounds on implementable strategies. -/
inductive Can : Block S n → (S → Prop) → Fin k → Goal k → Prop
  | done {P : S → Prop} {home : Fin k} {G : Goal k} (empty : G []) :
      Can [] P home G
  | node {P : S → Prop} {home : Fin k} {G : Goal k} {f : Move S n} {b : Block S n}
      (o : Offer S k) (empty : G []) (ok : Lawful (f::b) P home o)
      (more : ∀ d v, (∃ r, following f P o.dest d v r) →
        Can b (following f P o.dest d v) d (fun xs => G (mark home d v (o.size d) :: xs))) :
      Can (f::b) P home G

/-- Different representations may have unrelated state types. -/
def Same (b : Block S n) (q : S) (c : Block H n) (r : H) :=
  ∀ w, play b q w = play c r w

def Included (b : Block S n) (P : S → Prop) (c : Block H n) (R : H → Prop) :=
  ∀ q, P q → ∃ r, R r ∧ Same b q c r

variable {b : Block S n} {c : Block H n} {P : S → Prop} {R : H → Prop}
  {home : Fin k} {G : Goal k} {f : Move S n} {g : Move H n} {q : S} {r : H}

theorem Same.step (h : Same (f::b) q (g::c) r) (a : Fin n) :
    (f q a).1 = (g r a).1 ∧ Same b (f q a).2 c (g r a).2 :=
  ⟨(List.cons.inj (h [a])).1,fun w => (List.cons.inj (h (a::w))).2⟩

theorem lawful_iff (o : Offer S k) :
    Lawful b P home o ↔
    (∀ q, P q → home ≠ o.dest q → o.send q < o.size (o.dest q)) ∧
    ∃ decode : Fin k → Nat → List (Fin n) → List Bool,
      ∀ q, P q → home ≠ o.dest q → ∀ w, decode (o.dest q) (o.send q) w = play b q w := by
  classical
  constructor
  · rintro ⟨fit,ok⟩
    let hit := fun d i => ∃ q, P q ∧ o.dest q = d ∧ o.send q = i
    refine ⟨fit,(fun d i => if h : hit d i then play b (Classical.choose h) else fun _ => []),?_⟩
    intro q m h w
    have yes : hit (o.dest q) (o.send q) := ⟨q,m,rfl,rfl⟩
    dsimp only
    rw [dite_eq_left yes]
    obtain ⟨a,d,i⟩ := Classical.choose_spec yes
    exact (ok _ m _ a h d.symm i.symm w).symm
  rintro ⟨fit,read,ok⟩
  refine ⟨fit,?_⟩
  intro q a r d h e i w
  rw [← ok q a h,e,i,ok r d (e ▸ h)]

def copyOffer (o : Offer H k) (home : Fin k) (repr : ∀ q, P q → H)
    [DecidablePred P] : Offer S k :=
  ⟨fun q => if h : P q then o.dest (repr q h) else home,
   o.size,fun q => if h : P q then o.send (repr q h) else 0⟩

/-- Every obligation on the public itinerary and its declared costs
transfers contravariantly along residual inclusion. -/
theorem Can.pull (ok : Can c R home G) (len : b.length = c.length)
    (sub : Included b P c R) : Can b P home G := by
  classical
  induction ok generalizing b P with
  | done empty =>
    cases b with
    | nil => exact .done empty
    | cons => simp at len
  | @node R home G g c o empty legal more ih =>
    cases b with
    | nil => simp at len
    | cons f b =>
      let rep := fun q m => Classical.choose (sub q m)
      let a := copyOffer o home rep
      have dest (q) (m : P q) : a.dest q = o.dest (rep q m) := by simp [a,copyOffer,m]
      have send (q) (m : P q) : a.send q = o.send (rep q m) := by simp [a,copyOffer,m]
      have r (q) (m : P q) : R (rep q m) ∧ Same (f::b) q (g::c) (rep q m) :=
        Classical.choose_spec (sub q m)
      refine .node a empty ⟨?_,?_⟩ ?_
      · intro q m h
        rw [dest q m] at h
        rw [dest q m,send q m]
        exact legal.1 _ (r q m).1 h
      · intro q m y l h e i w
        rw [dest q m] at h
        rw [dest q m,dest y l] at e
        rw [send q m,send y l] at i
        exact ((r q m).2 w).trans ((legal.2 _ (r q m).1 _ (r y l).1 h e i w).trans
          ((r y l).2 w).symm)
      intro d v ex
      have next : Included b (following f P a.dest d v) c (following g R o.dest d v) := by
        rintro y ⟨q,m,e,i,t⟩
        have h := (r q m).2.step i
        rw [t] at h
        refine ⟨_,⟨_,(r q m).1,(dest q m).symm.trans e,i,?_⟩,h.2⟩
        exact Prod.ext h.1.symm rfl
      obtain ⟨q,m⟩ := ex
      obtain ⟨y,l,_⟩ := next q m
      exact ih d v ⟨y,l⟩ (Nat.succ.inj len) next

end Koto.Pilot
