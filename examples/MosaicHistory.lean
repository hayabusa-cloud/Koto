import MosaicCompiler

/-! A sequence of receipts admits a chain of source cuts. Each acceptance
is witnessed at its own cut. Probes within a receipt share one cut. -/
namespace Koto.Mosaic

open Prism

variable {E Y : Type} {p : Order E} {u v w : World E} {i j : E}
  {x y z : List E} {s t : List (List E)}

inductive Chain (p : Order E) : World E → List (Test E) → Prop
  | done {w : World E} : Chain p w []
  | more {w v : World E} {g : Test E} {tail : List (Test E)} (next : p.Cut v) (grow : w ⊑ₚ v)
      (accept : Accept v g) (rest : Chain p v tail) : Chain p w (g::tail)

def May (p : Order E) (s : Basis E) (gs : List (Test E)) :=
  ∃ w, p.Cut w ∧ Allows s w ∧ Chain p w gs

def start (E : Type) : Basis E := [[]]

variable {g : Test E} {gs hs : List (Test E)}

theorem Chain.lower (h : Chain p v gs) (a : u ⊑ₚ v) : Chain p u gs := by
  cases h with
  | done => exact .done
  | more c b k r => exact .more c (fun i e => b i (a i e)) k r

theorem may_iff : May p s gs ↔ ∃ x, x ∈ s ∧ Chain p (cone p x) gs := by
  constructor
  · rintro ⟨w,c,⟨x,m,a⟩,k⟩
    exact ⟨x,m,k.lower (a.least c)⟩
  rintro ⟨x,m,k⟩
  exact ⟨_,closed p x,⟨x,m,generates p x⟩,k⟩

theorem one : May p s [g] ↔ ∃ w, p.Cut w ∧ Allows s w ∧ Accept w g := by
  constructor
  · rintro ⟨w,_,a,b⟩
    cases b with
    | more c h d _ => exact ⟨_,c,a.more h,d⟩
  rintro ⟨w,c,a,b⟩
  exact ⟨w,c,a,.more c (fun _ e => e) b .done⟩

theorem possible : May p s [] ↔ s ≠ [] := by
  rw [may_iff]
  cases s with
  | nil => simp
  | cons a b => exact ⟨by simp,fun _ => ⟨a,List.mem_cons_self,.done⟩⟩

variable [DecidableRel p.rel]

theorem derivative : May p s (g::gs) ↔ May p (step p s g) gs := by
  constructor
  · rintro ⟨w,_,a,b⟩
    cases b with
    | @more _ v _ _ c h d rest =>
      exact ⟨v,c,(step_iff c).mpr ⟨v,c,a.more h,d,fun _ e => e⟩,rest⟩
  rintro ⟨v,c,m,h⟩
  obtain ⟨w,k,t,d,b⟩ := (step_iff c).mp m
  exact ⟨w,k,t,.more k (fun _ e => e) d (h.lower b)⟩

def run (p : Order E) [DecidableRel p.rel] (s : Basis E) (gs : List (Test E)) :=
  gs.foldl (step p) s

theorem factor : May p s (gs++hs) ↔ May p (run p s gs) hs := by
  induction gs generalizing s with
  | nil => rfl
  | cons g gs ih => rw [List.cons_append,derivative,ih]; rfl

theorem compiled : May p s gs ↔ run p s gs ≠ [] := by
  simpa only [List.append_nil] using
    (factor (p:=p) (s:=s) (gs:=gs) (hs:=[])).trans possible

theorem normalized (h : Thin p s) : Thin p (run p s gs) := by
  induction gs generalizing s with
  | nil => exact h
  | cons g gs ih => exact ih (s := step p s g) (irredundant p _)

def admit (p : Order E) [DecidableRel p.rel] (s : Basis E) (g : Test E) :=
  let next := step p s g
  if next.isEmpty then (false,s) else (true,next)

theorem admission : (admit p s g).1 = true ↔ May p s [g] := by
  rw [derivative,possible,admit]
  cases step p s g <;> simp

theorem retained (h : ¬ May p s [g]) : (admit p s g).2 = s := by
  rw [derivative,possible] at h
  have e := Classical.byContradiction h
  simp [admit,e]

end Koto.Mosaic
