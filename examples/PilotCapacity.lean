import PilotWorld

/-! Enumerate finite prescriptions on a domain. Independently, an
arbitrary population has finite residual capacity at a finite horizon. -/
namespace Koto.Pilot
open Mosaic
variable {S H : Type} {n k : Nat}

def assignments {A B : Type} [DecidableEq A] (defaultValue : B) (values : List B) :
    List A → List (A → B)
  | [] => [fun _ => defaultValue]
  | a::xs => (assignments defaultValue values xs).flatMap fun f =>
    values.map fun b i => if i = a then b else f i

theorem lists {A B : Type} [DecidableEq A] (defaultValue : B) {values : List B}
    {xs : List A} (f : A → B) (h : ∀ i, i ∈ xs → f i ∈ values) :
    ∃ g, g ∈ assignments defaultValue values xs ∧ ∀ i, i ∈ xs → g i = f i := by
  induction xs with
  | nil => exact ⟨_,List.mem_cons_self,by simp⟩
  | cons a xs ih =>
    obtain ⟨g,m,ok⟩ := ih (fun i d => h i (List.mem_cons_of_mem a d))
    refine ⟨_,List.mem_flatMap.mpr ⟨g,m,
      List.mem_map.mpr ⟨f a,h a List.mem_cons_self,rfl⟩⟩,?_⟩
    intro i d
    by_cases e : i = a
    · simp [e]
    simpa [e] using ok i ((List.mem_cons.mp d).resolve_left e)

def Encodes (b : Block S n) (P : S → Prop) (m : Nat) :=
  ∃ enc : S → Nat, (∀ q, P q → enc q < m) ∧
    ∀ q, P q → ∀ r, P r → enc q = enc r → Agree b q r

theorem finiteCapacity (b : Block S n) : ∃ m, Encodes b (fun _ => True) m := by
  induction b with
  | nil => exact ⟨1,fun _ => 0,fun _ _ => Nat.zero_lt_succ _,fun _ _ _ _ _ _ => rfl⟩
  | cons f b ih =>
    obtain ⟨m,enc,fit,ok⟩ := ih
    let cells := [true,false].flatMap fun v => (List.range m).map (Prod.mk v)
    let table := (assignments (false,0) cells (List.finRange n)).map List.ofFn
    have represented (q : S) : row f enc q ∈ table := by
      let val := fun a => ((f q a).1,enc (f q a).2)
      have all (i) (_ : i ∈ List.finRange n) : val i ∈ cells := by
        refine List.mem_flatMap.mpr ⟨(f q i).1,?_,
          List.mem_map.mpr ⟨_,List.mem_range.mpr (fit _ trivial),rfl⟩⟩
        cases (f q i).1 <;> simp
      obtain ⟨g,d,e⟩ := lists (false,0) val all
      have same : g = val := funext fun i => e i (List.mem_finRange i)
      exact List.mem_map.mpr ⟨g,d,congrArg List.ofFn same⟩
    refine ⟨table.length,fun q => number (row f enc q) table,?_,?_⟩
    · intro q _
      exact (List.getElem?_eq_some_iff.mp (readNumber (represented q))).choose
    intro q _ r _ e
    have left := readNumber (represented q)
    change number (row f enc q) table = number (row f enc r) table at e
    rw [e,readNumber (represented r)] at left
    have eq := (Option.some.inj left).symm
    apply split.mpr
    intro i
    have a := rowAt (f:=f) (label:=enc) (q:=q) (a:=i)
    rw [eq,rowAt] at a
    have z := Prod.mk.inj (Option.some.inj a).symm
    exact ⟨z.1,ok _ trivial _ trivial z.2⟩

theorem lowest (P : Nat → Prop) (e : ∃ m, P m) :
    ∃ m, P m ∧ ∀ j, P j → m ≤ j := by
  obtain ⟨m,h⟩ := e
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases a : ∃ j, j < m ∧ P j
    · obtain ⟨j,l,k⟩ := a
      exact ih j l k
    exact ⟨m,h,fun j k => Nat.le_of_not_gt (fun l => a ⟨j,l,k⟩)⟩

theorem minimumCapacity (b : Block S n) (P : S → Prop) :
    ∃ m, Encodes b P m ∧ ∀ j, Encodes b P j → m ≤ j := by
  obtain ⟨m,enc,fit,ok⟩ := finiteCapacity b
  exact lowest _ ⟨m,enc,fun q _ => fit q trivial,fun q _ r _ => ok q trivial r trivial⟩

def omitLetter (c i : Nat) := if i < c then i else i - 1

theorem shrinkLetter {i j c m : Nat} (a : c < m) (d : i < m) (e : i ≠ c) (f : j ≠ c) :
    omitLetter c i < m - 1 ∧ (omitLetter c i = omitLetter c j → i = j) := by
  unfold omitLetter
  split <;> split <;> omega

theorem additional {b : Block S n} {P : S → Prop} {q : S} {m : Nat}
    (extra : ¬ ∃ r, P r ∧ Agree b q r)
    (h : Encodes b (fun y => y = q ∨ P y) m) : 0 < m ∧ Encodes b P (m-1) := by
  obtain ⟨enc,fit,ok⟩ := h
  have a := fit q (.inl rfl)
  have diff (i) (p : P i) : enc i ≠ enc q :=
    fun e => extra ⟨i,p,ok q (.inl rfl) i (.inr p) e.symm⟩
  refine ⟨by omega,fun i => omitLetter (enc q) (enc i),?_,?_⟩
  · intro i p
    exact (shrinkLetter a (fit i (.inr p)) (diff i p) (diff i p)).1
  intro i p j t h
  exact ok i (.inr p) j (.inr t) ((shrinkLetter a (fit i (.inr p)) (diff i p) (diff j t)).2 h)

end Koto.Pilot
