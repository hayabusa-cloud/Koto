import FurlEvent

/-! The physical receive rule can use only a watched queue and
its actual head. The action index is a proof label. No sender index
travels across the wire, no equality check is required of the payload. -/
namespace Koto.FurlRun
open FurlFlow FurlHead FurlQueue FurlEvent RippleCut FurlEvent.Action

variable {P X : Type} [DecidableEq P]
inductive Exec (f : Flow) (p : Nat → P) (w : Nat → P → Prop) (x : Nat → X) :
    Cut → FIFO P X → List Action → List (P × X) → Cut → FIFO P X → Prop where
  | nil (c q) : Exec f p w x c q [] [] c q
  | issue {c q i es ys t u} : Can f c i →
      Exec f p w x (push c i) (write q (p i) (x i)) es ys t u →
      Exec f p w x c q (offer i :: es) ys t u
  | read {c q r v vs es ys t u} : w c.next r → q r = v :: vs →
      Exec f p w x (pop c) (drop q r) es ys t u →
      Exec f p w x c q (accept c.next :: es) ((r,v)::ys) t u

variable {f : Flow} {p : Nat → P} {w : Nat → P → Prop} {x : Nat → X}
  {c t : Cut} {q u : FIFO P X} {es : List Action} {ys : List (P × X)}

def receipts (p : Nat → P) (x : Nat → X) : List Action → List (P × X)
  | [] => []
  | offer _ :: l => receipts p x l
  | accept i :: l => (p i,x i) :: receipts p x l

theorem forward (h : Safe f p w) (m : Rep f p x c q) (run : Exec f p w x c q es ys t u) :
    Steps (dep f) (events c) es (events t) ∧ ys = receipts p x es ∧ Rep f p x t u := by
  induction run with
  | nil => exact ⟨.nil _,rfl,m⟩
  | issue a _ ih =>
    obtain ⟨r,e,b⟩ := ih (enqueue h m _ a)
    rw [sendEq] at r
    exact ⟨.cons (putReady _ |>.mpr a) r,e,b⟩
  | read l e _ ih =>
    obtain ⟨s,z,k,b⟩ := dequeue h m _ l _ _ e
    obtain ⟨r,a,o⟩ := ih b
    rw [readEq] at r
    exact ⟨.cons ((getReady _).mpr ⟨rfl,s⟩) r,by rw [receipts,z,k,a],o⟩

omit [DecidableEq P] in
theorem unique (e : events c = events t) : c = t := by
  have s : c.sent = t.sent := funext (fun i => congrFun e (offer i))
  have n : c.next = t.next := by
    have a : c.next < c.next ↔ c.next < t.next := Iff.of_eq (congrFun e (accept c.next))
    have b : t.next < c.next ↔ t.next < t.next := Iff.of_eq (congrFun e (accept t.next))
    omega
  cases c
  cases t
  simp_all

theorem backward (h : Safe f p w) (m : Rep f p x c q)
    (s : Steps (dep f) (events c) es (events t)) :
    ∃ u, Exec f p w x c q es (receipts p x es) t u := by
  induction es generalizing c q with
  | nil =>
    have e : events c = events t := by generalize events t = y at s ⊢; cases s; rfl
    obtain rfl := unique e
    exact ⟨_,.nil _ _⟩
  | cons a es ih =>
    cases s with
    | cons r tail =>
      cases a with
      | offer i =>
        have ok := (putReady _).mp r
        rw [← sendEq] at tail
        obtain ⟨u,b⟩ := ih (enqueue h m _ ok) tail
        exact ⟨u,.issue ok b⟩
      | accept i =>
        obtain ⟨rfl,sent⟩ := (getReady _).mp r
        obtain ⟨r,v,vs,l,e⟩ := (ready h m).mp sent
        obtain ⟨_,eq,z,m'⟩ := dequeue h m _ l _ _ e
        rw [← readEq] at tail
        obtain ⟨u,b⟩ := ih m' tail
        rw [receipts,eq,z]
        exact ⟨u,.read l e b⟩

theorem exact (h : Safe f p w) (m : Rep f p x c q) :
    (∃ u, Exec f p w x c q es ys t u) ↔
      Steps (dep f) (events c) es (events t) ∧ ys = receipts p x es := by
  constructor
  · rintro ⟨_,r⟩
    have e := forward h m r
    exact ⟨e.1,e.2.1⟩
  rintro ⟨s,rfl⟩
  exact backward h m s

end Koto.FurlRun
