import RippleCut

/-! Posts are nonblocking. A take needs its own post and one incoming
post. No inter-round edge except the local take-to-post dependency.
One logical clock component determines the lifetime of every message
to a fixed receiver, including messages that can arrive out of order. -/
namespace Koto.RippleClock
open RippleCut

inductive Event (A : Type) where
  | post (wave : Nat) (site : A)
  | take (wave : Nat) (site : A)
deriving DecidableEq

open Event
variable {A : Type} (src : Nat → A → A)

inductive Dep : Event A → Event A → Prop where
  | own (r i) : Dep (.post r i) (.take r i)
  | remote (r i) : Dep (.post r (src r i)) (.take r i)
  | next (r i) : Dep (.take r i) (.post (r+1) i)

def rank : Event A → Nat
  | .post r _ => 2*r
  | .take r _ => 2*r+1

theorem strict (a b) (e : Dep src a b) : rank a < rank b := by
  cases e <;> simp only [rank] <;> omega

def before (n : Nat) : Seen (Event A)
  | .post r _ | .take r _ => r < n

theorem closedBefore (n : Nat) : Closed (Dep src) (before n) := by
  intro a b h e
  cases e <;> simp only [before] at * <;> omega

def universeOf (xs : List A) : Nat → List (Event A)
  | 0 => []
  | n+1 => universeOf xs n ++ xs.map (post n) ++ xs.map (take n)

theorem counted (xs : List A) (n : Nat) :
    (universeOf xs n).length = 2*n*xs.length := by
  induction n with
  | zero => simp [universeOf]
  | succ n ih =>
    rw [universeOf,List.length_append,List.length_append,List.length_map,List.length_map,ih,
      Nat.mul_succ,Nat.add_mul]
    omega

theorem covers (xs : List A) (all : ∀ i, i ∈ xs) (n : Nat) (e : Event A) :
    e ∈ universeOf xs n ↔ before n e := by
  induction n with
  | zero => cases e <;> simp [universeOf,before]
  | succ n ih =>
    rw [universeOf,List.mem_append,List.mem_append,ih]
    cases e <;> simp [before,all] <;> omega

theorem finish (xs : List A) (all : ∀ i, i ∈ xs) (n : Nat)
    {s : Seen (Event A)} (bounded : Sub s (before n)) :
    ∃ order, Steps (Dep src) s order (before n) :=
  complete (xs:=universeOf xs n) rank (strict src) (closedBefore src n) bounded
    fun a m _ => (covers xs all n a).mpr m

variable (d : A) (s : Seen (Event A))

def pending (r : Nat) := s (post r (src r d)) ∧ ¬ s (take r d)

theorem prior (cl : Closed (Dep src) s) {r} (done : s (take r d)) :
    ∀ j ≤ r, s (take j d) := by
  induction r with
  | zero => intro j h; rwa [Nat.eq_zero_of_le_zero h]
  | succ r ih =>
    intro j h
    by_cases eq : j = r+1
    · exact eq ▸ done
    exact ih (cl _ _ (cl _ _ done (.own _ _)) (.next _ _)) j (by omega)

variable [DecidableEq A]

/-- This is a compiler recurrence. No clock rides on a data message. -/
def clock : Nat → A → Nat
  | 0,_ => 0
  | r+1,i =>
    if i = d then r+1 else max (clock r i) (clock r (src r i))

def left (r : Nat) := clock src d r (src r d)

def Across (k r : Nat) := left src d r ≤ k ∧ k ≤ r

theorem bounded (r : Nat) (i : A) : clock src d r i ≤ r := by
  induction r generalizing i with
  | zero => exact Nat.zero_le _
  | succ r ih =>
    rw [clock]
    split
    · exact Nat.le_refl _
    exact Nat.le_succ_of_le (Nat.max_le.mpr ⟨ih _,ih _⟩)

theorem forced (cl : Closed (Dep src) s) {r i} (sent : s (post r i)) :
    ∀ j < clock src d r i, s (take j d) := by
  induction r generalizing i with
  | zero => simp [clock]
  | succ r ih =>
    have got := cl _ _ sent (.next _ _)
    intro j h
    rw [clock] at h
    split at h
    next eq =>
      subst i
      exact prior src d s cl got j (by omega)
    have a := ih (cl _ _ got (.own _ _))
    have b := ih (cl _ _ got (.remote _ _))
    by_cases u : j < clock src d r i
    · exact a _ u
    exact b _ (by omega)

/-- All posts possible while d has consumed at most k messages, in
one and the same cut. A post immediately followed by a take at d
increments that site's component. -/
def maximal (n k : Nat) : Seen (Event A)
  | .post r i => r < n ∧ clock src d r i ≤ k
  | .take r i => r < n ∧ clock src d (r+1) i ≤ k

theorem legal (n k : Nat) : Closed (Dep src) (maximal src d n k) := by
  intro a b h e
  cases e with
  | next => exact ⟨Nat.lt_of_succ_lt h.1,h.2⟩
  | own r i =>
    have b := bounded src d r i
    simp only [maximal,clock] at h ⊢
    split at h <;> omega
  | remote r i =>
    have b := bounded src d r (src r i)
    simp only [maximal,clock] at h ⊢
    split at h <;> omega

theorem live (n k r : Nat) :
    pending src d (maximal src d n k) r ↔ r < n ∧ Across src d k r := by
  simp [pending,maximal,clock,Across,left]
  omega

theorem attain (xs : List A) (all : ∀ i, i ∈ xs) (n k : Nat) :
    ∃ l r, Steps (Dep src) empty l (maximal src d n k) ∧
      Steps (Dep src) (maximal src d n k) r (before n) := by
  have sub : Sub (maximal src d n k) (before n) := by
    intro e
    cases e <;> exact fun h => h.1
  obtain ⟨l,u⟩ := complete (xs:=universeOf xs n) rank (strict src) (legal src d n k)
    (s:=empty) (fun _ => False.elim) (fun e a _ => (covers xs all n e).mpr (sub _ a))
  obtain ⟨r,v⟩ := finish src xs all n sub
  exact ⟨l,r,u,v⟩


omit [DecidableEq A] in
theorem unique (xs : List A) (all : ∀ i, i ∈ xs) (nd : xs.Nodup) (n : Nat) :
    (universeOf xs n).Nodup := by
  induction n with
  | zero => exact .nil
  | succ n ih =>
    have one : (xs.map (post n)).Nodup :=
      List.pairwise_map.mpr (List.Pairwise.imp (fun e h => e (by simpa using h)) nd)
    have two : (xs.map (take n)).Nodup :=
      List.pairwise_map.mpr (List.Pairwise.imp (fun e h => e (by simpa using h)) nd)
    rw [universeOf,List.nodup_append,List.nodup_append]
    refine ⟨⟨ih,one,?_⟩,two,?_⟩
    · rintro _ a _ b rfl
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp b
      exact (Nat.lt_irrefl n) ((covers xs all n _).mp a)
    rintro _ a _ b rfl
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp b
    rcases List.mem_append.mp a with u|u
    · exact (Nat.lt_irrefl n) ((covers xs all n _).mp u)
    simp at u

omit [DecidableEq A] in
theorem work (xs : List A) (all : ∀ i, i ∈ xs) (nd : xs.Nodup) (n : Nat)
    {l} (r : Steps (Dep src) empty l (before n)) : l.length = 2*n*xs.length := by
  rw [← counted xs n]
  have same (e) : e ∈ l ↔ e ∈ universeOf xs n := by
    simp only [items r,covers xs all,empty,not_false_eq_true,and_true]
  exact Nat.le_antisymm ((once r).length_le_of_subset (fun _ => (same _).mp))
    ((unique xs all nd n).length_le_of_subset (fun _ => (same _).mpr))

def Safe (n : Nat) (color : Nat → Nat) :=
  ∀ u l, Steps (Dep src) empty l u → Sub u (before n) →
    ∀ i j, i < j → pending src d u i → pending src d u j → color i ≠ color j

def Separate (lo : Nat → Nat) (n : Nat) (color : Nat → Nat) :=
  ∀ i j, i < j → j < n → lo j ≤ i → color i ≠ color j

theorem criterion (xs : List A) (all : ∀ i, i ∈ xs) (n : Nat) (color : Nat → Nat) :
    Safe src d n color ↔ Separate (left src d) n color := by
  constructor
  · intro ok i j lt top meet
    obtain ⟨l,_,r,_⟩ := attain src d xs all n i
    have sub : Sub (maximal src d n i) (before n) := by
      intro e; cases e <;> exact fun h => h.1
    exact ok _ l r sub i j lt
      ((live src d _ _ _).mpr ⟨Nat.lt_trans lt top,bounded src d _ _,Nat.le_refl _⟩)
      ((live src d _ _ _).mpr ⟨top,meet,Nat.le_of_lt lt⟩)
  intro sep u l run sub i j lt pi pj
  apply sep i j lt (sub _ pj.1)
  exact Nat.le_of_not_gt fun h =>
    pi.2 (forced src d u (closed (by intro _ _ h; exact False.elim h) run) pj.1 i h)

end Koto.RippleClock
