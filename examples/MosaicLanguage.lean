import MosaicLabel

/-! Admission means there exists an advancing explanation of the entire
accepted word. A failed request has no semantic effect. -/
namespace Koto.Mosaic

open Prism

variable {E Y : Type} {p : Order E} {u v w : World E} {i j : E}
  {x y z : List E} {s t : List (List E)}

abbrev Rule (E : Type) (n : Nat) := Fin n → Test E
abbrev Rules (E : Type) (n : Nat) := List (Rule E n)
variable {n : Nat} {rules : Rules E n} {prior : List (Test E)} {word : List (Fin n)}
  {g : Test E} {a : Fin n}

open scoped Classical in
noncomputable def source (p : Order E) :
    List (Test E) → Rules E n → List (Fin n) → List Bool
  | _,[],_ => []
  | _,_::_,[] => []
  | past,f::fs,i::is =>
    let after := past ++ [f i]
    if May p (start E) after then true :: source p after fs is
    else false :: source p past fs is

variable [DecidableRel p.rel]

def lower (p : Order E) [DecidableRel p.rel] (f : Rule E n) : Move (Basis E) n :=
  fun s i => admit p s (f i)

def block (p : Order E) [DecidableRel p.rel] (fs : Rules E n) : Block (Basis E) n :=
  fs.map (lower p)

theorem accepted (h : May p s [g]) :
    admit p s g = (true,step p s g) := by
  rw [derivative,possible] at h
  simp [admit,h]

theorem declined (h : ¬May p s [g]) : admit p s g = (false,s) := by
  have a := Bool.eq_false_iff.mpr fun e => h (admission.mp e)
  exact Prod.ext a (retained h)

theorem refinement :
    play (block p rules) (run p (start E) prior) word = source p prior rules word := by
  induction rules generalizing prior word with
  | nil => rfl
  | cons f fs ih =>
    cases word with
    | nil => rfl
    | cons a word =>
      change play (lower p f :: block p fs) _ _ = _
      rw [source]
      simp only [play,lower]
      split
      next h =>
        rw [accepted (factor.mp h)]
        have r : run p (start E) (prior ++ [f a]) =
            step p (run p (start E) prior) (f a) := by simp [run]
        simpa only [r] using congrArg (List.cons true) (ih (prior:=prior ++ [f a]) (word:=word))
      next h =>
        rw [declined (fun m => h (factor.mpr m))]
        exact congrArg (List.cons false) ih

variable [BEq E] [LawfulBEq E]

def compile (p : Order E) [DecidableRel p.rel] [BEq E] (fs : Rules E n) : List Table :=
  (build (block p fs) [start E]).code

theorem numberZero {C : Type} [BEq C] [LawfulBEq C] (v : C) : number v [v] = 0 := by
  simp [number]

theorem root {S : Type} [BEq S] (b : Block S n) (q : S) :
    (build b [q]).label q = 0 := by
  cases b with
  | nil => rfl
  | cons f t =>
    simp only [build,rows,List.map_cons,List.map_nil,unique,List.contains_nil,
      Bool.false_eq_true,↓reduceIte,numberZero]

theorem compilation : execute (compile p rules) 0 word = source p [] rules word := by
  have e := correct (b:=block p rules) (domain:=[start E]) (q:=start E)
    List.mem_cons_self word
  rw [root] at e
  exact e.trans (refinement (prior:=[]) (p:=p) (rules:=rules))

theorem publicEquivalence {past other : List (Test E)} {domain : List (Basis E)}
    (m : run p (start E) past ∈ domain) (d : run p (start E) other ∈ domain) :
    (build (block p rules) domain).label (run p (start E) past) =
    (build (block p rules) domain).label (run p (start E) other) ↔
      ∀ w, source p past rules w = source p other rules w := by
  rw [label_iff m d,Agree]
  simp only [refinement]

end Koto.Mosaic
