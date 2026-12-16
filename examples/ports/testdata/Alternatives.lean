import Prediction
import Repair

/-! Prediction from several independently owned scoreboards. Each report
    names public observations. A shared name groups observations, never
    physical requests. The worker knows the joint population of turns. -/
open Koto Koto.Port Koto.Port.Cut Koto.Port.Cut.Handoff
open Prediction

namespace Alternatives

/-- On a single port we recover the original least batch exactly.
    Only live keys can occur in the residual test. -/
theorem single {n} (s : CutData (Fin n)) (l : Lifetime.Loans)
    {a i b} (known : a ⊆ i) (valid : b ⊆ i) :
    repairs (port s l s.base) a i b ↔ Repair.pending s l a i ⊆ b := by
  have h := one s List.mem_finRange l s.base
  have equiv (d) : predicts (port s l s.base) d i ↔ Repair.preserves s l d i := by
    constructor
    · intro keep f _
      rw [least s List.mem_finRange]
      exact fun x y eq => Fin.ext ((factor _ h d i).mp keep f x y eq)
    · intro keep
      apply (residual ..).mpr
      intro x y u mem
      have sub : u ⊆ s.base.ledger.live := by
        cases p : depth s x y <;> simp [port,p] at mem
        subst u
        exact fun _ m => (List.mem_filter.mp m).1
      have ok := keep (u.filter (· ∉ i)) (fun _ m => sub (List.mem_filter.mp m).1)
      have sep := (h (i ++ u.filter (· ∉ i)) x y).mp ⟨u,mem,by
        simp only [List.subset_def,List.mem_filter,decide_eq_true_eq,List.mem_append]; grind⟩
      exact (h _ x y).mpr fun eq => sep (congrArg Fin.val
        ((least s List.mem_finRange ..).mp ok x y eq))
  rw [← Repair.minimum s l known valid]
  simp only [repairs,valid,true_and,equiv]

variable {X Q V : Type}

structure Board (X Q : Type) where
  grant : Q
  bit : X → Bool

/-- Two red turns at the reachable cut after the board has cleared.
    Only the clock can still hide their difference. -/
def readBit (openClock value : Bool) :=
  (Scoreboard.view (if openClock then [Scoreboard.c] else []) (if value then 1 else 0)).val

theorem bit_iff : ∀ grant x y, readBit grant x ≠ readBit grant y ↔ grant ∧ x ≠ y := by
  decide +kernel

def signals (bs : List (Board X Q)) : Causes X Q :=
  fun x y => (bs.filter fun b => b.bit x != b.bit y).map fun b => [b.grant]

def views [DecidableEq Q] (bs : List (Board X Q)) (d : List Q) (x : X) (r : {b // b ∈ bs}) :=
  readBit (d.contains r.val.grant) (r.val.bit x)

variable (bs : List (Board X Q))

theorem split (d x y) : separates (signals bs) d x y ↔
    ∃ b ∈ bs, b.grant ∈ d ∧ b.bit x ≠ b.bit y := by
  simp [Prediction.separates,signals]
  grind

theorem observed [DecidableEq Q] : presents (signals bs) (views bs) := by
  intro d x y
  rw [split]
  constructor
  · rintro ⟨r,m,g,diff⟩ eq
    exact (bit_iff _ _ _).mpr ⟨List.contains_iff_mem.mpr g,diff⟩ (congrFun eq ⟨r,m⟩)
  · intro ne
    apply Classical.byContradiction
    intro none
    apply ne
    funext r
    exact Classical.byContradiction fun e =>
      let h := (bit_iff _ _ _).mp e
      none ⟨r.val,r.property,List.contains_iff_mem.mp h.1,h.2⟩

/-- For single-grant observations all dependence is visible already
    at the current cut. Arbitrary witnesses still require residuals. -/
theorem determines [DecidableEq Q] (d i) : predicts (signals bs) d i ↔
    ∀ x y, views bs d x = views bs d y → views bs i x = views bs i y := by
  constructor
  · intro h x y
    simpa using (factor _ (observed bs) d i).mp h [] x y
  · intro rule f x y hit
    obtain ⟨r,m,g,diff⟩ := (split bs _ _ _).mp hit
    rcases List.mem_append.mp g with mem|mem
    · apply mono _ (List.subset_append_left _ _)
      exact (observed bs _ x y).mpr fun eq => (observed bs i x y).mp
        ((split bs _ _ _).mpr ⟨r,m,mem,diff⟩) (rule x y eq)
    · exact (split bs _ _ _).mpr ⟨r,m,List.mem_append_right _ mem,diff⟩

section Incidence

variable [DecidableEq V] (keys : List Q) (cover : Q → V → Bool)

/-- The worker already knows the row. Each key names just one board.
    Its bit can vary in exactly the rows covered by that key. -/
def panel : List (Board (V × Bool) Q) :=
  keys.map fun q => ⟨q,fun x => cover q x.1 && x.2⟩

def rows : Causes (V × Bool) Q :=
  fun x y => (if x.1 = y.1 then [] else [[]]) ++ signals (panel keys cover) x y

theorem indexed [DecidableEq Q] : presents (rows keys cover)
    (fun d x => (x.1,views (panel keys cover) d x)) := by
  apply joint _ _ (observed _)
  intro d x y
  by_cases e : x.1 = y.1 <;> simp [Prediction.separates,e]

def covers (d : List Q) (v : V) := ∃ q ∈ d, q ∈ keys ∧ cover q v = true

theorem gap (d : List Q) (v : V) (x y : Bool) :
    separates (rows keys cover) d (v,x) (v,y) ↔ covers keys cover d v ∧ x ≠ y := by
  have eq : rows keys cover (v,x) (v,y) = signals (panel keys cover) (v,x) (v,y) := by
    simp [rows]
  unfold Prediction.separates
  rw [eq]
  change separates _ _ _ _ ↔ _
  rw [split]
  simp only [panel,List.mem_map,covers]
  constructor
  · rintro ⟨_,⟨q,m,rfl⟩,g,diff⟩
    exact ⟨⟨q,g,m,by cases h : cover q v <;> simp_all⟩,by grind⟩
  · rintro ⟨⟨q,g,m,t⟩,diff⟩
    exact ⟨_,⟨q,m,rfl⟩,g,by simpa [t]⟩

theorem cover_iff (d i) : predicts (rows keys cover) d i ↔
    ∀ v, covers keys cover i v → covers keys cover d v := by
  constructor
  · intro h v hv
    have diff := h [] (v,false) (v,true) ((gap keys cover _ _ _ _).mpr ⟨by simpa,by decide⟩)
    simpa [gap] using diff
  · rintro h f ⟨v,x⟩ ⟨u,y⟩ diff
    by_cases eq : v = u
    · subst u
      obtain ⟨⟨q,m,key,e⟩,sep⟩ := (gap keys cover _ _ _ _).mp diff
      refine (gap keys cover _ _ _ _).mpr ⟨?_,sep⟩
      rcases List.mem_append.mp m with old|later
      · obtain ⟨r,g,k,b⟩ := h v ⟨q,old,key,e⟩
        exact ⟨r,List.mem_append_left _ g,k,b⟩
      · exact ⟨q,List.mem_append_right _ later,key,e⟩
    · exact ⟨[],by simp [rows,eq],by simp⟩

/-- Selecting a smallest repair includes set cover at the same budget,
    even with one bit per grant and the row retained. -/
theorem selection (full : ∀ v, ∃ q ∈ keys, cover q v = true) (b) :
    repairs (rows keys cover) [] keys b ↔ b ⊆ keys ∧ ∀ v, ∃ q ∈ b, cover q v = true := by
  rw [worst _ (by simp), List.nil_append, cover_iff]
  refine and_congr_right fun sub => ?_
  constructor
  · intro h v
    obtain ⟨q,m,g⟩ := full v
    obtain ⟨r,t,_,p⟩ := h v ⟨q,m,m,g⟩
    exact ⟨r,t,p⟩
  · intro h v _
    obtain ⟨q,m,g⟩ := h v
    exact ⟨q,m,sub m,g⟩

end Incidence

section Representation

variable [DecidableEq Q]

/-- A finite supply of rows, one for every subset of the grant names. -/
def subsets : List Q → List (List Q)
  | [] => [[]]
  | q :: qs =>
    let rest := subsets qs
    rest ++ rest.map (q :: ·)

private theorem row (keys d : List Q) :
    keys.filter (· ∈ d) ∈ subsets keys := by
  induction keys with
  | nil => simp [subsets]
  | cons q keys ih =>
    by_cases h : q ∈ d
    · simp [subsets,h,ih]
    · simp [subsets,h,ih]

variable (keys : List Q) (c : List Q → Q → Bool)

/-- A column varies in row z exactly when it lies outside c(z).
    Every finite closure becomes the prediction closure of such a cut. -/
def outside (q : Q) (z : {z // z ∈ subsets keys}) := !c z.val q

theorem universal (all : ∀ q, q ∈ keys)
    (extensive : ∀ d q, q ∈ d → c d q = true)
    (cut : ∀ d z, (∀ r ∈ d, c z r = true) → ∀ q, c d q = true → c z q = true)
    (d q) :
    closure (rows keys (outside keys c)) d q ↔ c d q = true := by
  rw [closure,cover_iff]
  simp [covers,outside,all]
  constructor
  · intro keep
    let z := keys.filter (· ∈ d)
    apply cut z d (fun r m => extensive _ _ (by simpa [z,all] using m))
    cases h : c z q with
    | true => rfl
    | false =>
      obtain ⟨r,m,bad⟩ := keep z (row keys d) h
      have good := extensive z r (by simp [z,all,m])
      exact absurd good (by simpa using bad)
  · intro haveQ z _ miss
    apply Classical.byContradiction
    intro none
    have h := cut d z (fun r m => by
      cases hr : c z r
      · exact False.elim (none ⟨r,m,hr⟩)
      · rfl) q haveQ
    simp [h] at miss

end Representation

end Alternatives

#print axioms Alternatives.single
#print axioms Alternatives.bit_iff
#print axioms Alternatives.split
#print axioms Alternatives.observed
#print axioms Alternatives.determines
#print axioms Alternatives.indexed
#print axioms Alternatives.gap
#print axioms Alternatives.cover_iff
#print axioms Alternatives.selection
#print axioms Alternatives.universal
