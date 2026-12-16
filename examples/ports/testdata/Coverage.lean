import Lanes

/-! How much public history must a receiver keep? An update can leave the
    label unchanged and still matter later. The observer here decides when
    the current label predicts every future offer at a fixed cut. -/
open Koto Koto.Port Koto.Port.Cut Koto.Port.Cut.Handoff
open Koto.Lifetime (Key)

namespace Coverage

variable {n : Nat} (s : CutData (Fin n)) (l : Lifetime.Loans)

/-- Permission coverage depends on the observations alone. The alphabet
    budgets and surviving projection do not participate in the test. -/
def need := (Menu.compile s l 1 (fun _ => 1) (fun _ => 0)).needed

theorem independent (tags symbols kept) :
    (Menu.compile s l tags symbols kept).needed = need s l := by
  simp only [need,Menu.needed,Menu.compiled]

private theorem live : need s l ⊆ s.base.ledger.live := by
  unfold need Menu.needed
  rw [Menu.compiled]
  exact fun _ h => (List.mem_filter.mp h).1

def ready (done : List Key) :=
  Robust s (Menu.report s l done) l s.base s.base.ledger.live

theorem ready_iff (done) : ready s l done ↔ need s l ⊆ done :=
  Menu.coverage s l 1 (fun _ => 1) (fun _ => 0) done

def same (a b : List Key) :=
  ∀ batch, batch ⊆ s.base.ledger.live →
    (ready s l (a ++ batch) ↔ ready s l (b ++ batch))

def mask (done : List Key) (q : {q // q ∈ need s l}) := done.contains q.val

private theorem probe (done : List Key) (q : {q // q ∈ need s l}) :
    ready s l (done ++ Update.outside s.base.ledger.live [q.val]) ↔ q.val ∈ done := by
  rw [ready_iff]
  constructor
  · intro sub
    have h := sub q.property
    simpa [Update.outside] using h
  · intro known r mem
    by_cases h : r = q.val
    · exact List.mem_append_left _ (h.symm ▸ known)
    · exact List.mem_append_right _ (List.mem_filter.mpr ⟨live s l mem,by simp [h]⟩)

/-- Each missing relevant key has a distinguishing continuation, even if
    every earlier packet could arrive again in that continuation. -/
theorem residual (a b) : same s l a b ↔ mask s l a = mask s l b := by
  constructor
  · intro eq
    funext q
    have h := eq (Update.outside s.base.ledger.live [q.val]) (fun _ h => (List.mem_filter.mp h).1)
    rw [probe,probe] at h
    simp [mask,h]
  · intro eq batch _
    rw [ready_iff,ready_iff]
    have iffMem (k) (m : k ∈ need s l) : k ∈ a ↔ k ∈ b := by
      simpa [mask] using Bool.eq_iff_iff.mp (congrFun eq ⟨k,m⟩)
    constructor
    · intro sub k m
      exact List.mem_append.mpr ((List.mem_append.mp (sub m)).imp_left (iffMem k m).mp)
    · intro sub k m
      exact List.mem_append.mpr ((List.mem_append.mp (sub m)).imp_left (iffMem k m).mpr)

def subset (bits : {q // q ∈ need s l} → Bool) :=
  ((need s l).attach.filter bits).map Subtype.val

theorem roundtrip (bits) : mask s l (subset s l bits) = bits := by
  funext q
  apply Bool.eq_iff_iff.mpr
  simp only [mask,List.contains_iff_mem,subset,List.mem_map,List.mem_filter]
  constructor
  · rintro ⟨r,⟨_,hit⟩,eq⟩
    exact Subtype.ext eq ▸ hit
  · exact fun hit => ⟨q,⟨List.mem_attach _ _,hit⟩,rfl⟩

/-- Every bit pattern is realizable. An exact implementation must distinguish
    them even if it only answers whether the final prediction is available. -/
theorem lower {M : Type} (store : List Key → M)
    (exactAfter : ∀ a b, a ⊆ s.base.ledger.live → b ⊆ s.base.ledger.live →
      store a = store b → same s l a b) :
    Function.Injective fun bits => store (subset s l bits) := by
  have allowed (bits) : subset s l bits ⊆ s.base.ledger.live := by
    intro q m
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp m
    exact live s l r.property
  intro a b eq
  have sameMask := (residual s l _ _).mp (exactAfter _ _ (allowed a) (allowed b) eq)
  simpa only [roundtrip] using sameMask

private theorem support {x y k} (gap : depth s x y = some k) :
    required l s.base s.base.rest k ⊆ need s l := by
  intro q h
  apply Classical.byContradiction
  intro miss
  let other := Update.outside s.base.ledger.live [q]
  have ok : ready s l other := by
    apply (ready_iff ..).mpr
    intro r m
    have ne : r ≠ q := by rintro rfl; contradiction
    exact List.mem_filter.mpr ⟨live s l m,by simp [ne]⟩
  have every : ∀ i, i ∈ List.finRange n := List.mem_finRange
  have hidden : Menu.report s l other x = Menu.report s l other y := by
    apply congrArg Fin.val
    apply Classical.byContradiction
    intro diff
    obtain ⟨j,hj,sub⟩ := (distinguished ..).mp diff
    have eq := Option.some.inj (hj.symm.trans gap)
    subst j
    have ne : q ∉ [q] := of_decide_eq_true (List.mem_filter.mp (sub h)).2
    exact ne (by simp)
  have final := (least s every l s.base _ _).mp ok x y hidden
  exact (distinguished ..).mpr ⟨k,gap,fun _ m => (List.mem_filter.mp m).1⟩ final

/-- Restricting delivered permissions to the mask preserves every
    intermediate label and the answer to the final coverage test. -/
theorem label_eq {a b} (eq : mask s l a = mask s l b) (more : List Key) :
    Menu.report s l (a ++ more) = Menu.report s l (b ++ more) := by
  have rows : row s (List.finRange n) l s.base (a ++ more) =
      row s (List.finRange n) l s.base (b ++ more) := by
    funext x
    rw [row,row,List.map_inj_left]
    intro y _
    cases h : depth s x y with
    | none => rfl
    | some k =>
      simp [compatible]
      rw [Bool.eq_iff_iff]
      simp only [List.all_eq_true]
      apply forall_congr'
      intro q
      apply forall_congr'
      intro m
      have e : q ∈ a ↔ q ∈ b := by
        simpa [mask] using Bool.eq_iff_iff.mp (congrFun eq ⟨q,support s l h m⟩)
      simp [e]
  funext x
  simp only [Menu.report,Barrier.index,label,table,rows]

theorem scoreboard : need Scoreboard.score Scoreboard.loans =
    [Scoreboard.c,Scoreboard.b,Scoreboard.a] := by decide +kernel

end Coverage

#print axioms Coverage.independent
#print axioms Coverage.residual
#print axioms Coverage.lower
#print axioms Coverage.label_eq
#print axioms Coverage.scoreboard
