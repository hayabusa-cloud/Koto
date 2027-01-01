import MastBound

/-! Reliable keyed fan-in. Competing writers can overtake. A slot
remains occupied until its key is requested. No fairness or timing
assumption is used for an already supplied finite permutation. -/
namespace Koto.MastOrder
variable {K V : Type} [DecidableEq K]
abbrev Store (K V : Type) := K → Option V

def write (s : Store K V) (k : K) (v : Option V) : Store K V :=
  fun i => if i = k then v else s i

inductive Drain : List K → List (K × V) → Store K V → List V → Prop where
  | done : Drain [] [] (fun _ => none) []
  | load {i v xs k ks s out} : s k = none → s i = none →
      Drain (k::ks) xs (write s i (some v)) out →
      Drain (k::ks) ((i,v)::xs) s out
  | take {k ks xs s v out} : s k = some v → Drain ks xs (write s k none) out →
      Drain (k::ks) xs s (v::out)

theorem functional {ks xs s a b} (p : Drain (V:=V) (K:=K) ks xs s a)
    (q : Drain ks xs s b) : a = b := by
  induction p generalizing b with
  | done => cases q; rfl
  | load h _ _ ih =>
    cases q with
    | load _ _ r => exact ih r
    | take e _ => rw [h] at e; contradiction
  | take h _ ih =>
    cases q with
    | load e _ _ => rw [h] at e; contradiction
    | take e r => rw [h] at e; rw [Option.some.inj e,ih r]

variable (f : K → V)
structure Stock (ks xs : List K) (s : Store K V) : Prop where
  unique : ks.Nodup
  distinct : xs.Nodup
  covers : ∀ i, i ∈ ks ↔ i ∈ xs ∨ s i = some (f i)
  free : ∀ i, i ∈ xs → s i = none
  typed : ∀ i v, s i = some v → v = f i

omit [DecidableEq K] in
theorem empty {xs s} (h : Stock f [] xs s) : xs = [] ∧ s = fun _ => none := by
  constructor
  · cases xs with
    | nil => rfl
    | cons i l => exact False.elim (List.not_mem_nil ((h.covers i).mpr (.inl (.head _))))
  funext i
  cases a : s i with
  | none => rfl
  | some v =>
    have d := h.typed i v a
    rw [d] at a
    exact False.elim (List.not_mem_nil ((h.covers i).mpr (.inr a)))

theorem admit {ks j xs s} (h : Stock f ks (j::xs) s) :
    Stock f ks xs (write s j (some (f j))) := by
  obtain ⟨no,nd⟩ := List.nodup_cons.mp h.distinct
  refine ⟨h.unique,nd,?_,?_,?_⟩
  · intro i
    rw [h.covers]
    by_cases e : i = j <;> simp [write,e]
  · intro i m
    have n : i ≠ j := fun e => no (e ▸ m)
    simp [write,n,h.free i (.tail _ m)]
  intro i v eq
  by_cases e : i = j
  · simpa [write,e,eq_comm] using eq
  exact h.typed _ _ (by simpa [write,e] using eq)

theorem remove {k ks xs s} (h : Stock f (k::ks) xs s) (a : s k = some (f k)) :
    Stock f ks xs (write s k none) := by
  obtain ⟨no,nd⟩ := List.nodup_cons.mp h.unique
  refine ⟨nd,h.distinct,?_,?_,?_⟩
  · intro i
    by_cases e : i = k
    · have n : k ∉ xs := by intro m; rw [h.free k m] at a; contradiction
      simp [e,no,n,write]
    simpa [e,write] using h.covers i
  · intro i m
    simp [write,h.free i m]
  intro i v eq
  by_cases e : i = k
  · simp [write,e] at eq
  exact h.typed _ _ (by simpa [write,e] using eq)

theorem complete {ks xs s} (h : Stock f ks xs s) :
    Drain ks (xs.map fun i => (i,f i)) s (ks.map f) := by
  cases ks with
  | nil =>
    obtain ⟨rfl,rfl⟩ := empty f h
    exact .done
  | cons k ks =>
    cases a : s k with
    | some v =>
      rw [h.typed k _ a] at a
      exact .take a (complete (remove f h a))
    | none =>
      have m := (h.covers k).mp (.head _)
      cases xs with
      | nil => simp [a] at m
      | cons j xs => exact .load a (h.free j (.head _)) (complete (admit f h))
termination_by ks.length + xs.length
decreasing_by all_goals subst_vars; simp <;> omega

theorem reorder (ks xs : List K) (nd : ks.Nodup) (perm : xs.Perm ks) (out : List V) :
    Drain ks (xs.map fun i => (i,f i)) (fun _ => none) out ↔ out = ks.map f := by
  have a := complete f (ks:=ks) (xs:=xs) (s:=fun _ => none)
    ⟨nd,perm.nodup_iff.mpr nd,fun i => by simp [perm.mem_iff],fun _ _ => rfl,
      fun _ _ e => nomatch e⟩
  exact ⟨fun b => functional b a,fun e => e.symm ▸ a⟩

end Koto.MastOrder
