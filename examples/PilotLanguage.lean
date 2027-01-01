import PilotJoint

/-! Start from the history semantics, without committing to an observation
summary. Even a resolver that retains every earlier private action can be
compared through its remaining verdict function. -/
namespace Koto.Pilot
open Mosaic
variable {S H : Type} {n k : Nat}

open Prism
variable {E : Type} {p : Order E} {rules : Rules E n} {G : Goal k} {home : Fin k}

open scoped Classical in
noncomputable def logStep (p : Order E) (f : Rule E n) : Move (List (Test E)) n :=
  fun h i =>
    let next := h ++ [f i]
    if May p (start E) next then (true,next) else (false,h)

noncomputable def logs (p : Order E) (rules : Rules E n) := rules.map (logStep p)

theorem history (p : Order E) (past : List (Test E)) (word : List (Fin n)) :
    play (logs p rules) past word = source p past rules word := by
  induction rules generalizing past word with
  | nil => rfl
  | cons f fs ih =>
    cases word with
    | nil => rfl
    | cons i w =>
      change play (logStep p f :: logs p fs) past (i::w) = _
      rw [source,play]
      unfold logStep
      split <;> simp [*]

theorem identical {b : Block S n} {c : Block H n} {s : S} {h : H}
    (len : b.length = c.length) (eq : Same b s c h) :
    Can b (fun q => q ∈ [s]) home G ↔ Can c (fun q => q ∈ [h]) home G := by
  constructor
  · intro ok
    apply ok.pull len.symm
    intro q m
    rw [List.mem_singleton.mp m]
    exact ⟨s,List.mem_cons_self,fun w => (eq w).symm⟩
  intro ok
  apply ok.pull len
  intro q m
  rw [List.mem_singleton.mp m]
  exact ⟨h,List.mem_cons_self,eq⟩

variable [DecidableRel p.rel]

theorem substitute (past : List (Test E)) :
    Can (logs p rules) (fun h => h ∈ [past]) home G ↔
    Can (block p rules) (fun q => q ∈ [Mosaic.run p (start E) past]) home G := by
  apply identical (by simp [logs,block])
  intro w
  rw [history,refinement]

variable [BEq E] [LawfulBEq E]

def compileAt (p : Order E) [DecidableRel p.rel] [BEq E] (rules : Rules E n)
    (past : List (Test E)) (fee : Price k) (home : Fin k) :=
  target fee (block p rules) (Mosaic.run p (start E) past) home

def live (p : Order E) [DecidableRel p.rel] [BEq E] (rules : Rules E n)
    (past : List (Test E)) (fee : Price k) (home : Fin k) (word : List (Fin n)) :=
  launch fee (block p rules) (Mosaic.run p (start E) past) home word

theorem synthesis {fee : Price k} (mono : Rising fee) (past : List (Test E))
    (c : Nat) :
    Can (logs p rules) (fun h => h ∈ [past]) home (within fee 0 home c) ↔
      (compileAt p rules past fee home).cost ≤ c :=
  (substitute past).trans (original mono _ _)

theorem correct (past : List (Test E)) (fee : Price k) (word : List (Fin n)) :
    let out := live p rules past fee home word
    results out = source p past rules word ∧
    out.length = min rules.length word.length ∧
    cost fee 0 home out ≤ (compileAt p rules past fee home).cost := by
  obtain ⟨a,l,e⟩ := compiledRun (fee:=fee) (home:=home)
    (block p rules) (Mosaic.run p (start E) past) word
  exact ⟨a.trans refinement,by simpa [live,block] using l,e⟩

end Koto.Pilot
