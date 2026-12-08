import Proof.CutoverProgress

namespace Koto.RetryWitness

abbrev Steps (n : Nat) := List (Nat × Fin n)

def cost : Steps n → Nat
  | [] => 0
  | (c,_) :: rest => c + cost rest

/-- Follow the supplied edges from the installed entry, including their costs. -/
def follow (g : RetryPolicy.Graph n) (x : Fin n) : Steps n → Option (Fin n)
  | [] => some x
  | (c,y) :: rest => if (c,y) ∈ g x then follow g y rest else none

private theorem follow_append (g : RetryPolicy.Graph n) (x : Fin n) (p q : Steps n) :
    follow g x (p ++ q) = (follow g x p).bind (fun y => follow g y q) := by
  induction p generalizing x with
  | nil => rfl
  | cons e p ih => rcases e with ⟨c,y⟩; by_cases h : (c,y) ∈ g x <;> simp [follow,h,ih]

private theorem cost_append (p q : Steps n) : cost (p ++ q) = cost p + cost q := by
  induction p with
  | nil => simp [cost]
  | cons e p ih => cases e; simp [cost,ih,Nat.add_assoc]

inductive Evidence (n : Nat) where
  | path (steps : Steps n)
  | cycle (stem loop : Steps n)

def Evidence.valid (w : Evidence n) (g : RetryPolicy.Graph n) (x : Fin n) : Bool :=
  match w with
  | .path p => (follow g x p).isSome
  | .cycle p q => (follow g x p).any fun y => follow g y q == some y && 0 < cost q

/-- Least number of traversals of a positive cycle that exhausts the given credit
    and spends at least one further wait. The initial path can already do so. -/
def repetitions (initial gain credit : Nat) : Nat :=
  if credit < initial then 0 else (credit-initial) / gain + 1

theorem repetitions_le (positive : 0 < gain) :
    repetitions initial gain credit ≤ r ↔ credit < initial + r * gain := by
  by_cases crossed : credit < initial
  · simp [repetitions,crossed]; omega
  · have div := Nat.div_lt_iff_lt_mul positive (y := r) (x := credit-initial)
    simp only [repetitions,ite_eq_right crossed]
    omega

def Evidence.times (w : Evidence n) (credit : Nat) : Nat :=
  match w with
  | .path _ => 0
  | .cycle p q => repetitions (cost p) (cost q) credit

def Evidence.word (w : Evidence n) (r : Nat) : Steps n :=
  match w with
  | .path p => p
  | .cycle p q => p ++ (List.replicate r q).flatten

def Evidence.spent (w : Evidence n) (r : Nat) : Nat :=
  match w with
  | .path p => cost p
  | .cycle p q => cost p + r * cost q

private theorem closed_power (h : follow g y q = some y) (r : Nat) :
    follow g y (List.replicate r q).flatten = some y ∧
    cost (List.replicate r q).flatten = r * cost q := by
  induction r with
  | zero => simp [follow,cost]
  | succ k ih =>
    simp [List.replicate_succ,follow_append,cost_append,h,ih.1,ih.2,Nat.succ_mul,Nat.add_comm]

private theorem expansion {w : Evidence n} (ok : w.valid g x = true) (r : Nat) :
    ∃ y, follow g x (w.word r) = some y ∧ cost (w.word r) = w.spent r := by
  cases w with
  | path p =>
    obtain ⟨y,h⟩ := Option.isSome_iff_exists.mp ok
    exact ⟨y,h,rfl⟩
  | cycle p q =>
    cases first : follow g x p with
    | none => simp [Evidence.valid,first] at ok
    | some y =>
      simp [Evidence.valid,first] at ok
      have power := closed_power ok.1 r
      exact ⟨y,by simp [Evidence.word,follow_append,first,power.1],
        by simp [Evidence.word,Evidence.spent,cost_append,power.2]⟩

/-- The remaining word forces each packet's edge, including its destination. -/
def along (g : RetryPolicy.Graph n) : RetryPolicy.Policy (Fin n × Steps n) :=
  fun a c b => a.2 = (c,b.1) :: b.2 ∧ RetryPolicy.edges g a.1 c b.1

private theorem steps_path (h : follow g x p = some y) :
    RetryPolicy.Path (along g) (x,p) p.length (cost p) (y,[]) := by
  induction p generalizing x with
  | nil => cases h; exact .stop
  | cons e p ih =>
    rcases e with ⟨c,z⟩
    by_cases edge : (c,z) ∈ g x
    · exact .next (y := (z,p)) ⟨rfl,edge⟩ (ih (by simpa [follow,edge] using h))
    · simp [follow,edge] at h

open Cutover Cutover.Progress

def Realizes (loans : Lifetime.Loans) (s : State) (g : RetryPolicy.Graph n) (x : Fin n)
    (w : Evidence n) (r : Nat) (ps : List Packet) (es : List BranchExecution.Event) : Prop :=
  ∃ y, Window loans (along g) s (x,w.word r) ps es
    ⟨s.endpoint,s.ticket+(w.word r).length⟩ (y,[]) ∧ (observations es).length = w.spent r

/-- Each represented edge has a ticketed realization in the printed order
    at the same pending endpoint and with the same physical loans. -/
theorem realizes (single : perPacket g = true) (active : s.endpoint.source.program.depth ≠ 0)
    (ok : w.valid g x = true) (r : Nat) :
    ∃ ps es, Realizes loans s g x w r ps es := by
  obtain ⟨y,h,amount⟩ := expansion ok r
  have unitEdge : ∀ ⦃a c b⦄, along g a c b → c ≤ 1 := fun _ _ _ edge =>
    (perPacket_iff g).mp single edge.2
  obtain ⟨ps,es,run,used⟩ := realize_path (loans := loans) unitEdge active (steps_path h) s.ticket
  exact ⟨ps,es,y,run,used.trans amount⟩

def Overrun (loans : Lifetime.Loans) (s : State) (g : RetryPolicy.Graph n) (x : Fin n)
    (past : List BranchExecution.Event) (limit credit : Nat) (w : Evidence n) : Prop :=
  ∃ ps es, Realizes loans s g x w (w.times credit) ps es ∧
    Sequence.pollBudget limit limit (observations (past ++ es)) = none

theorem overrun (before : Sequence.pollBudget limit limit (observations past) = some credit)
    (single : perPacket g = true) (active : s.endpoint.source.program.depth ≠ 0)
    (ok : w.valid g x = true) (excess : credit < w.spent (w.times credit)) :
    Overrun loans s g x past limit credit w := by
  obtain ⟨ps,es,y,run,used⟩ := realizes (loans := loans) single active ok (w.times credit)
  refine ⟨ps,es,⟨y,run,used⟩,?_⟩
  cases h : Sequence.pollBudget limit limit (observations (past ++ es)) with
  | none => rfl
  | some left =>
    have total := (remaining before run.project.2.1 left).mp h
    omega

private theorem forget (run : Window loans (along g) s a ps es t b) :
    Window loans (RetryPolicy.edges g) s a.1 ps es t b.1 := by
  induction run with
  | stop => exact .stop
  | step delivered charged edge _ tail => exact .step delivered charged edge.2 tail

theorem Overrun.not_fits (h : Overrun loans s g x past limit credit w) :
    ¬ Fits loans s (RetryPolicy.edges g) x past limit := by
  rintro fits
  obtain ⟨_,_,⟨_,run,_⟩,rejected⟩ := h
  have accepted := fits (forget run)
  simp [rejected] at accepted

/-- One checked closed walk suffices to refute every finite allowance from
    this entry, independently of the numerical solver's implementation. -/
theorem unbounded (loans : Lifetime.Loans) (single : perPacket g = true)
    (active : s.endpoint.source.program.depth ≠ 0)
    (ok : (Evidence.cycle p q).valid g x = true) : additional? s g x = none := by
  have positive : 0 < cost q := by
    cases first : follow g x p <;> simp [Evidence.valid,first] at ok
    exact ok.2
  cases h : additional? s g x with
  | none => rfl
  | some b =>
    have start : Sequence.pollBudget b b (observations []) = some b := rfl
    have fits := (additional_fits (loans := loans) (s := s) (x := x) start single).mp (by simp [h])
    have excess := (repetitions_le (initial := cost p) (credit := b) positive).mp (Nat.le_refl _)
    exact ((overrun start single active ok excess).not_fits fits).elim

end Koto.RetryWitness
