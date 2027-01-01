import MosaicWidth

/-! A finite sequence of private requests. The receiver has no earlier
record. The only observation is the stream of public verdicts. -/
namespace Koto.Mosaic

open Prism

variable {E Y : Type} {p : Order E} {u v w : World E} {i j : E}
  {x y z : List E} {s t : List (List E)}

variable {S C : Type} {n : Nat}
abbrev Move (S : Type) (n : Nat) := S → Fin n → Bool × S
abbrev Block (S : Type) (n : Nat) := List (Move S n)
abbrev Row := List (Bool × Nat)
abbrev Table := List Row

variable {f : Move S n} {b : Block S n} {domain : List S} {a : Fin n} {q r : S}

def play : Block S n → S → List (Fin n) → List Bool
  | [],_,_ => []
  | _::_,_,[] => []
  | f::b,q,a::as =>
    let e := f q a
    e.1 :: play b e.2 as

def Agree (b : Block S n) (q r : S) := ∀ xs, play b q xs = play b r xs

theorem split :
    Agree (f::b) q r ↔
      ∀ a, (f q a).1 = (f r a).1 ∧ Agree b (f q a).2 (f r a).2 := by
  constructor
  · intro h i
    exact ⟨(List.cons.inj (h [i])).1,fun w => (List.cons.inj (h (i::w))).2⟩
  intro h w
  cases w with
  | nil => rfl
  | cons i w => simp only [play,(h i).1,(h i).2 w]

def next (f : Move S n) (domain : List S) [BEq S] :=
  (domain.flatMap fun q => (List.finRange n).map fun a => (f q a).2).eraseDups

theorem reachable [BEq S] [LawfulBEq S] :
    r ∈ next f domain ↔ ∃ q, q ∈ domain ∧ ∃ a, (f q a).2 = r := by
  simp [next,List.mem_eraseDups,List.mem_finRange]

theorem advance [BEq S] [LawfulBEq S] (m : q ∈ domain) :
    (f q a).2 ∈ next f domain := reachable.mpr ⟨_,m,_,rfl⟩

def unique [BEq C] : List C → List C
  | [] => []
  | x::xs => if xs.contains x then unique xs else x :: unique xs

theorem member [BEq C] [LawfulBEq C] {c : C} {cs : List C} :
    c ∈ unique cs ↔ c ∈ cs := by
  induction cs with
  | nil => rfl
  | cons x xs ih =>
    rw [unique]
    split
    next h =>
      rw [ih,List.mem_cons]
      exact ⟨Or.inr,fun e => e.elim (fun d => d.symm ▸ List.contains_iff_mem.mp h) id⟩
    rw [List.mem_cons,List.mem_cons,ih]

theorem distinct [BEq C] [LawfulBEq C] (cs : List C) : (unique cs).Nodup := by
  induction cs with
  | nil => exact .nil
  | cons x xs ih =>
    rw [unique]
    split
    · exact ih
    next h => exact List.nodup_cons.mpr ⟨fun e => h (List.contains_iff_mem.mpr (member.mp e)),ih⟩

def number [BEq C] (x : C) : List C → Nat
  | [] => 0
  | y::ys => if x == y then 0 else 1 + number x ys

theorem readNumber [BEq C] [LawfulBEq C] {c : C} {cs : List C} (h : c ∈ cs) :
    cs[number c cs]? = some c := by
  induction cs with
  | nil => cases h
  | cons x xs ih =>
    rw [number]
    split
    next e => simp [beq_iff_eq.mp e]
    next e =>
      have m := (List.mem_cons.mp h).resolve_left fun k => e (beq_iff_eq.mpr k)
      rw [Nat.add_comm,List.getElem?_cons_succ,ih m]

def row (f : Move S n) (label : S → Nat) (q : S) : Row :=
  List.ofFn fun a =>
    let t := f q a
    (t.1,label t.2)

def rows (domain : List S) (f : Move S n) (label : S → Nat) : Table :=
  unique (domain.map (row f label))

def fetch (tab : Table) (k : Nat) (a : Fin n) :=
  ((tab[k]?.getD [])[a.val]?).getD (false,0)

theorem rowAt {label : S → Nat} :
    (row f label q)[a.val]? = some ((f q a).1,label (f q a).2) := by
  simp [row]

theorem present (m : q ∈ domain) (label : S → Nat) :
    (rows domain f label)[number (row f label q) (rows domain f label)]? =
      some (row f label q) :=
  readNumber (member.mpr (List.mem_map.mpr ⟨q,m,rfl⟩))

theorem lookup (m : q ∈ domain) (label : S → Nat) :
    fetch (rows domain f label) (number (row f label q) (rows domain f label)) a =
      ((f q a).1,label (f q a).2) := by
  rw [fetch,present m label]
  simp [rowAt]

structure Image (S : Type) where
  label : S → Nat
  code : List Table

def build [BEq S] : Block S n → List S → Image S
  | [],_ => ⟨fun _ => 0,[]⟩
  | f::b,d =>
    let tail := build b (next f d)
    let table := rows d f tail.label
    ⟨fun q => number (row f tail.label q) table,table :: tail.code⟩

def execute : List Table → Nat → List (Fin n) → List Bool
  | [],_,_ => []
  | _::_,_,[] => []
  | tab::rest,k,a::as =>
    let e := fetch tab k a
    e.1 :: execute rest e.2 as

theorem correct [BEq S] [LawfulBEq S] (m : q ∈ domain) (word : List (Fin n)) :
    execute (build b domain).code ((build b domain).label q) word = play b q word := by
  induction b generalizing q domain word with
  | nil => rfl
  | cons f b ih =>
    cases word with
    | nil => rfl
    | cons i w =>
      simp only [build,execute,lookup m,play]
      rw [ih (advance m)]

end Koto.Mosaic
