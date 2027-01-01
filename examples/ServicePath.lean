import ServiceHandoff

/-! The synthesis input can be the language of ordinary (unswitched)
service paths. A single controller works for all paths, including
unbounded branching and reconvergence. -/
namespace Koto.ServicePath
open ServiceHandoff
variable {S A I O : Type} {q h n m : Nat}

abbrev Table (A : Type) (q h : Nat) := A → Fin q → Fin h
variable (r : Edge S) (a : S → A)

inductive Path : S → List A → Prop
  | one (s) : Path s [a s]
  | more {s t xs} : r s t → Path t xs → Path s (a s::xs)

def language (xs : List A) := ∃ s, Path r a s xs

def key (send : S → Fin q) (s : S) := (a s,send s)

def Possible (q h : Nat) := ∃ send : S → Fin q, Deadline r (key a send) h

variable (d : Table A q h)

def Fits : Nat → List A → Prop
  | _, [] => True
  | n, b::xs => ∃ i, (d b i).val < n ∧ Fits (d b i).val xs

def Covers (L : List A → Prop) := ∀ xs, L xs → Fits d h xs

theorem relax {xs} (ok : Fits d n xs) (le : n ≤ m) : Fits d m xs := by
  cases xs with
  | nil => trivial
  | cons x xs =>
    obtain ⟨i,b,t⟩ := ok
    exact ⟨i,Nat.lt_of_lt_of_le b le,t⟩

theorem size {xs} (ok : Fits d n xs) : xs.length ≤ n := by
  induction xs generalizing n with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    obtain ⟨i,b,t⟩ := ok
    exact Nat.le_trans (Nat.succ_le_succ (ih t)) b

def Ranked (send : S → Fin q) :=
  ∀ s t, r s t → d (a t) (send t) < d (a s) (send s)

theorem projects {send} (ok : Ranked r a d send) {s xs} (path : Path r a s xs) :
    Fits d ((d (a s) (send s)).val+1) xs := by
  induction path with
  | one s => exact ⟨send s,Nat.lt_succ_self _,trivial⟩
  | @more s t xs e _ ih => exact ⟨send s,Nat.lt_succ_self _,relax d ih (ok s t e)⟩

def Allows (s : S) (n : Nat) := ∀ xs, Path r a s xs → Fits d n xs

/-- The least sufficient horizon at a state is one more than one
of its local table entries. The same entry suffices for every branch. -/
theorem first {s : S} (ok : Allows r a d s n) (small : ∀ m, Allows r a d s m → n ≤ m) :
    ∃ i, (d (a s) i).val + 1 = n := by
  obtain ⟨i,b,_⟩ := ok _ (.one s)
  by_cases has : ∃ i, (d (a s) i).val + 1 = n
  · exact has
  have down {j : Fin q} (v : (d (a s) j).val < n) : (d (a s) j).val < n-1 := by
    have ne : (d (a s) j).val+1 ≠ n := fun e => has ⟨j,e⟩
    omega
  have shorter : Allows r a d s (n-1) := by
    intro xs path
    cases path with
    | one => exact ⟨i,down b,trivial⟩
    | more e p =>
      obtain ⟨j,lt,f⟩ := ok _ (.more e p)
      exact ⟨j,down lt,f⟩
  have := small _ shorter
  omega

theorem synthesize (ok : Covers d (language r a)) :
    ∃ send, Ranked r a d send := by
  have minAt (s : S) := least (n := h) (P := Allows r a d s) (fun xs p => ok _ ⟨s,p⟩)
  let need (s) := (minAt s).choose
  have allows (s) : Allows r a d s (need s) := (minAt s).choose_spec.1
  have low (s) : ∀ i, Allows r a d s i → need s ≤ i := (minAt s).choose_spec.2
  have found (s) := first r a d (allows s) (low s)
  let send (s) := (found s).choose
  have eq (s) : (d (a s) (send s)).val+1 = need s := (found s).choose_spec
  refine ⟨send,fun s t e => ?_⟩
  change (d (a t) (send t)).val + 1 ≤ (d (a s) (send s)).val
  rw [eq]
  apply low
  intro xs v
  obtain ⟨i,lt,f⟩ := allows s _ (.more e v)
  rw [← eq] at lt
  exact relax d f (Nat.le_of_lt_succ lt)

theorem table : Covers d (language r a) ↔ ∃ send, Ranked r a d send := by
  refine ⟨synthesize r a d,?_⟩
  rintro ⟨send,ok⟩ xs ⟨s,path⟩
  exact relax d (projects r a d ok path) (d _ _).isLt

theorem deadline (pos : 0 < h) {send} (s : Ranked r a d send) :
    Deadline r (key a send) h :=
  (ranking r _ pos).mpr ⟨fun b => d b.1 b.2,s⟩

/-- The path criterion quantifies over all encoders and every live
replacement at a matching tag. The ordinary paths do not switch. -/
theorem equivalence (pos : 0 < h) :
    Possible r a q h ↔ ∃ f : Table A q h, Covers f (language r a) := by
  constructor
  · rintro ⟨send,safe⟩
    obtain ⟨f,ok⟩ := (ranking r _ pos).mp safe
    exact ⟨fun b i => f (b,i),(table r a _).mpr ⟨send,ok⟩⟩
  rintro ⟨f,ok⟩
  obtain ⟨send,t⟩ := synthesize r a f ok
  exact ⟨send,deadline r a f pos t⟩

/-- A client may add an arbitrary repertoire of local implementations.
All representatives of the same tag remain eligible across owners. -/
def union {X : I → Type} (next : ∀ i : I, Edge (X i)) : Edge (Sigma X) :=
  fun x y => ∃ i s t, x = ⟨i,s⟩ ∧ y = ⟨i,t⟩ ∧ next i s t

variable {X : I → Type} (next : ∀ i, Edge (X i)) (label : ∀ i, X i → A)

theorem shared :
    Covers d (language (union next) (fun x => label x.1 x.2)) ↔
      ∀ i, Covers d (language (next i) (label i)) := by
  constructor
  · intro ok i
    obtain ⟨send,desc⟩ := (table _ _ _).mp ok
    apply (table _ _ _).mpr
    exact ⟨fun s => send ⟨i,s⟩,fun s t e => desc _ _ ⟨i,s,t,rfl,rfl,e⟩⟩
  intro each
  have ready (i) := (table _ _ _).mp (each i)
  apply (table _ _ _).mpr
  refine ⟨fun x => (ready x.1).choose x.2,?_⟩
  rintro x y ⟨i,s,t,rfl,rfl,e⟩
  exact (ready i).choose_spec s t e

theorem composition (pos : 0 < h) :
    Possible (union next) (fun x => label x.1 x.2) q h ↔
      ∃ d : Table A q h, ∀ i, Covers d (language (next i) (label i)) := by
  rw [equivalence _ _ pos]
  exact exists_congr fun f => shared f next label

end Koto.ServicePath
