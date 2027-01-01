import EbbView

/-! Independent local histories before and after a simultaneous field
change. The old owner advertises exactly its state at the cut. -/
namespace Koto.EbbSplit
open EbbView MovingNeeds
variable {A V R M : Type} [DecidableEq A]

abbrev Act (V R : Type) := V → V × R
abbrev Batch (A V : Type) := (A → V) → A → V

structure Row (V R : Type) where
  old : V
  left : Act V R
  right : Act V R

def send (r : Row V R) := (r.left r.old).1

def finish (r : Row V R) (v : V) :=
  ((r.right v).1,(r.left r.old).2,(r.right v).2)

def settle (f : Batch A V) (i : A) (u : A → Row V R) :=
  finish (u i) (f (fun j => send (u j)) i)

def still (v : V) (d : R) : Row V R := ⟨v,fun x => (x,d),fun x => (x,d)⟩

theorem push (u : A → Row V R) (j : A) (x : Row V R) :
    (fun a => send (put u j x a)) = put (fun a => send (u a)) j (send x) := by
  funext a
  by_cases e : a = j <;> simp [put,e]

/-- All possible local histories are allowed, including a nonmodifying
consumer that retains its received state. A remote row's other details
can be erased even if its own replies are fully visible locally. -/
theorem remote (f : Batch A V) {i j : A} (ne : i ≠ j) (x y : Row V R) :
    Same (settle f i) j x y ↔ Same (fun u => f u i) j (send x) (send y) := by
  constructor
  · intro h u
    let d := (x.left x.old).2
    let v := fun a => still (u a) d
    have t := congrArg Prod.fst (h v)
    simp only [settle,push,show put v j x i = v i by simp [put,ne],
      show put v j y i = v i by simp [put,ne]] at t
    exact t
  intro h u
  have a : put u j x i = u i := by simp [put,ne]
  have b : put u j y i = u i := by simp [put,ne]
  simp only [settle,push,a,b,h (fun k => send (u k))]

omit [DecidableEq A] in
theorem finite {f : Batch A V} {i : A} (loc : Local (fun u => f u i)) :
    Local (settle (R:=R) f i) := by
  obtain ⟨xs,h⟩ := loc
  refine ⟨i::xs,?_⟩
  intro u v e
  have a := h (fun j => send (u j)) (fun j => send (v j))
    (fun j m => congrArg send (e j (.tail _ m)))
  simp only [settle,a,e i (.head _)]

def deliver (i : A) (msg : A → Row V R → M) (j : A) (x : Row V R) :
    Sum (Row V R) M := if i = j then .inl x else .inr (msg j x)

theorem principal (f : Batch A V) (i : A) (loc : Local (fun u => f u i))
    (msg : A → Row V R → M) (v : V) (d : R) :
    Compiles (settle f i) (deliver i msg) ↔
      ∀ j, i ≠ j → ∀ x y, msg j x = msg j y →
        Same (fun u => f u i) j (send x) (send y) := by
  rw [EbbView.exact _ _ (v,d,d) (finite loc)]
  constructor
  · intro h j ne x y e
    exact (remote f ne x y).mp (h j x y (by simp [deliver,ne,e]))
  intro h j x y e
  by_cases eq : i = j
  · have same : x = y := by simpa [deliver,eq] using e
    exact fun _ => by rw [same]
  exact (remote f eq x y).mpr (h j eq x y (by simpa [deliver,eq] using e))

/-- For projection a data message must distinguish every possible
sample, even if the protocol may transmit any encoding of the row. -/
theorem copy (σ : A → A) (i : A) (ne : i ≠ σ i)
    (msg : A → Row V R → M) (v : V) (d : R) :
    Compiles (settle (fun u k => u (σ k)) i) (deliver i msg) ↔
      ∀ x y, msg (σ i) x = msg (σ i) y → send x = send y := by
  rw [principal (fun u k => u (σ k)) i ⟨[σ i],fun _ _ h => h _ (.head _)⟩ _ v d]
  constructor
  · intro h x y e
    simpa [put] using h _ ne x y e (fun _ => v)
  intro h j _ x y e u
  by_cases eq : σ i = j
  · subst j
    simp [put,h x y e]
  simp [put,eq]

def packet (edge : A → Bool) (j : A) (x : Row V R) :=
  if edge j then some (send x) else none

theorem edges (f : Batch A V) (i : A) (loc : Local (fun u => f u i))
    (edge : A → Bool) (v : V) (d : R) :
    Compiles (settle f i) (deliver i (packet (R:=R) (V:=V) edge)) ↔
      ∀ j, i ≠ j → Need (fun u => f u i) j → edge j = true := by
  rw [principal f i loc _ v d]
  constructor
  · intro h j ne need
    cases e : edge j with
    | true => rfl
    | false =>
      apply False.elim
      apply (EbbView.absent _ _).mp _ need
      intro x y
      exact h j ne (still x d) (still y d) (by simp [packet,e])
  intro h j ne x y eq
  cases e : edge j with
  | true =>
    have same : send x = send y := by simpa [packet,e] using eq
    intro u
    rw [same]
  | false =>
    exact (EbbView.absent _ _).mpr (fun yes => by cases (h j ne yes).symm.trans e) _ _

/-- The executable decoder substitutes any default at missing ports. -/
theorem run (f : Batch A V) (i : A) (loc : Local (fun u => f u i))
    (edge : A → Bool) (v : V) (u : A → Row V R)
    (ok : ∀ j, i ≠ j → Need (fun s => f s i) j → edge j = true) :
    finish (u i) (f (fun j => if i = j then send (u i)
      else (packet edge j (u j)).getD v) i) = settle f i u := by
  apply congrArg (finish (u i))
  apply (MovingNeeds.principal loc _).mpr (fun _ h => h)
  intro j need
  by_cases e : i = j
  · simp [e]
  simp [e,packet,ok _ e need]

end Koto.EbbSplit
