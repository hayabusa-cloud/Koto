import Init

/-! A service cut is an opportunity to replace the suspended implementation.
Every matching continuation is legal. One activation either discharges the
obligation or performs one service step and exposes the next cut. -/
namespace Koto.ServiceHandoff
variable {S B O : Type} {h n : Nat}

theorem least {P : Nat → Prop} (ok : P n) :
    ∃ i, P i ∧ ∀ j, P j → i ≤ j := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases p : ∃ m, m < n ∧ P m
    · obtain ⟨m,lt,s⟩ := p
      exact ih m lt s
    exact ⟨n,ok,fun j a => Nat.le_of_not_lt fun e => p ⟨j,e,a⟩⟩

abbrev Edge (S : Type) := S → S → Prop
abbrev Pay (S O : Type) := S → O → Prop
variable (r : Edge S) (key : S → B)

/-- n successive activations that keep the obligation pending. Every
activation is free to select a different representative of the key. -/
def delay (b : B) : Nat → Prop
  | 0 => True
  | m+1 => ∃ x y, key x = b ∧ r x y ∧ delay (key y) m

def Deadline (h : Nat) := ∀ s, ¬ delay r key (key s) h

def Descends (d : B → Fin h) := ∀ x y, r x y → d (key y) < d (key x)

theorem shorten {m n} (le : m ≤ n) {b} (a : delay r key b n) : delay r key b m := by
  induction m generalizing n b with
  | zero => trivial
  | succ m ih =>
    cases n with
    | zero => omega
    | succ n =>
      obtain ⟨x,y,e,s,f⟩ := a
      exact ⟨x,y,e,s,ih (by omega : m ≤ n) f⟩

theorem length {d : B → Fin h} (ok : Descends r key d) {b} (a : delay r key b n) :
    n ≤ (d b).val := by
  induction n generalizing b with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    obtain ⟨x,y,e,s,v⟩ := a
    subst b
    exact Nat.lt_of_le_of_lt (ih v) (ok x y s)

theorem ranking (pos : 0 < h) : Deadline r key h ↔ ∃ d : B → Fin h, Descends r key d := by
  constructor
  · intro hit
    have all (b : B) : ¬ delay r key b h := by
      cases h with
      | zero => omega
      | succ h =>
        rintro ⟨x,y,e,s,a⟩
        exact hit x ⟨x,y,rfl,s,a⟩
    have best (b) := least (P := fun n => ¬ delay r key b n) (all b)
    let d (b) := (best b).choose
    have ok (b) : ¬ delay r key b (d b) := (best b).choose_spec.1
    have small (b) : ∀ j, ¬ delay r key b j → d b ≤ j := (best b).choose_spec.2
    have gt (b) : 0 < d b := Nat.pos_of_ne_zero fun e => ok b (e.symm ▸ (show delay r key b 0 from trivial))
    have le (b) := small b h (all b)
    refine ⟨fun b => ⟨d b - 1,by have := le b; omega⟩,fun x y step => ?_⟩
    have lt : d (key y) ≤ d (key x) - 1 := by
      apply small
      intro wrong
      apply ok (key x)
      have a : delay r key (key x) (d (key x)-1+1) := ⟨x,y,rfl,step,wrong⟩
      rwa [Nat.sub_add_cancel (gt _)] at a
    change d (key y)-1 < d (key x)-1
    have := gt (key y)
    omega
  rintro ⟨d,ok⟩ x a
  exact Nat.not_le_of_lt (d (key x)).isLt (length r key ok a)

variable (pay : Pay S O)
def Ready := ∀ s, (∃ o, pay s o) ∨ ∃ y, r s y

/-- All possible owners must be able to act. Terminal activations count. -/
def must (b : B) : Nat → Prop
  | 0 => False
  | m+1 => ∀ x, key x = b → ((∃ o, pay x o) ∨ ∃ y, r x y) ∧
      ∀ y, r x y → must (key y) m

theorem response (ready : Ready r pay) (b : B) :
    must r key pay b n ↔ ¬ delay r key b n := by
  induction n generalizing b with
  | zero => simp [must,delay]
  | succ n ih =>
    constructor
    · rintro ok ⟨s,t,e,h,l⟩
      exact (ih _).mp ((ok s e).2 t h) l
    intro a s e
    exact ⟨ready s,fun t step => (ih _).mpr fun b => a ⟨s,t,e,step,b⟩⟩

theorem total (pos : 0 < h) :
    (∀ x, must r key pay (key x) h) ↔ Ready r pay ∧ ∃ d : B → Fin h, Descends r key d := by
  rw [← ranking r key pos]
  constructor
  · intro safe
    have ready : Ready r pay := by
      cases h with
      | zero => omega
      | succ h => exact fun x => (safe x x rfl).1
    exact ⟨ready,fun x => (response r key pay ready _).mp (safe x)⟩
  exact fun ⟨ready,d⟩ x => (response r key pay ready _).mpr (d x)

theorem noInfinite (ok : Deadline r key h) (x y : Nat → S) (a : ∀ i, r (x i) (y i))
    (join : ∀ i, key (y i) = key (x (i+1))) : False := by
  have run (n i : Nat) : delay r key (key (x i)) n := by
    induction n generalizing i with
    | zero => trivial
    | succ n ih => exact ⟨_,_,rfl,a i,by rw [join]; exact ih _⟩
  exact ok (x 0) (run h 0)

inductive Run : B → List S → O → Prop
  | last {s o} : pay s o → Run (key s) [s] o
  | next {s t xs o} : r s t → Run (key t) xs o → Run (key s) (s::xs) o

/-- A local equation. Cyclic unproductive solutions are possible until
the independent deadline check is applied. -/
def Implements (contract : B → O → Prop) :=
  ∀ s o, contract (key s) o ↔ pay s o ∨ ∃ t, r s t ∧ contract (key t) o

variable {contract : B → O → Prop}

theorem sound (loc : Implements r key pay contract) {b xs o} (run : Run r key pay b xs o) :
    contract b o := by
  induction run with
  | last step => exact (loc _ _).mpr (.inl step)
  | next step _ ih => exact (loc _ _).mpr (.inr ⟨_,step,ih⟩)

theorem bound {d : B → Fin h} (ok : Descends r key d) {b xs o} (run : Run r key pay b xs o) :
    0 < xs.length ∧ xs.length ≤ (d b).val+1 := by
  induction run with
  | last => simp
  | next step _ ih =>
    simp only [List.length_cons]
    exact ⟨Nat.succ_pos _,Nat.succ_le_succ (Nat.le_trans ih.2 (ok _ _ step))⟩

theorem realize (loc : Implements r key pay contract) (ready : Ready r pay)
    (ok : Deadline r key h) {s o} (wanted : contract (key s) o) :
    ∃ xs, Run r key pay (key s) (s::xs) o ∧ xs.length < h := by
  have all (n : Nat) (x) (enable : must r key pay (key x) n) (a : contract (key x) o) :
      ∃ xs, Run r key pay (key x) (x::xs) o ∧ xs.length < n := by
    induction n generalizing x with
    | zero => contradiction
    | succ n ih =>
      rcases (loc _ _).mp a with term|⟨y,step,q⟩
      · exact ⟨[],.last term,Nat.succ_pos _⟩
      obtain ⟨xs,run,b⟩ := ih y ((enable x rfl).2 y step) q
      exact ⟨_,.next step run,Nat.succ_lt_succ b⟩
  exact all h s ((response r key pay ready _).mpr (ok _)) wanted

end Koto.ServiceHandoff
