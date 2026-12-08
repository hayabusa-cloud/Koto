import Proof.AdmissionEvidence

/-! Old permits may still be in transit while a new binding starts issuing.
    The old release check suffices for the union exactly under route inclusion,
    including the degenerate old binding that can never retire. -/
namespace Koto.LoanAuthority
open Lifetime (Key)
open Sequence (Resource)

def Includes (old new : Route) : Prop :=
  old.kind = new.kind ∧ ∀ i ∈ old.sites, i ∈ new.sites

instance (a b : Route) : Decidable (Includes a b) :=
  inferInstanceAs (Decidable (a.kind = b.kind ∧ ∀ i ∈ a.sites, i ∈ b.sites))

def reusable (old added : List Route) : Bool :=
  decide ((∃ a ∈ old, a.sites = []) ∨ ∀ b ∈ added, ∃ a ∈ old, Includes a b)

theorem reuse_sound {old added : List Route} (ok : reusable old added = true) {k : Kind} {v : View}
    (ready : obstruction k v old = none) : obstruction k v (old ++ added) = none := by
  rcases of_decide_eq_true ok with ⟨a,mem,empty⟩ | covers
  · have hit := ((obstruction_exact ..).mp ready a mem).1
    simp [empty] at hit
  · apply (obstruction_exact ..).mpr
    intro b member
    rcases List.mem_append.mp member with prior | extra
    · exact (obstruction_exact ..).mp ready b prior
    · obtain ⟨a,owned,typed,within⟩ := covers b extra
      obtain ⟨⟨i,site,hit⟩,no⟩ := (obstruction_exact ..).mp ready a owned
      refine ⟨⟨i,within i site,hit⟩,?_⟩
      intro q candidate
      obtain ⟨tag,unfinished,holds⟩ := (possible_iff ..).mp candidate
      exact no q ((possible_iff ..).mpr ⟨typed ▸ tag,unfinished,fun j h => holds j (within j h)⟩)

/-- The old guard returns the same first counterexample as the combined guard,
    so a compiler can erase all checks introduced by the extension. -/
theorem reuse_guard {old added : List Route} (ok : reusable old added = true) (k : Kind) (v : View) :
    obstruction k v (old ++ added) = obstruction k v old := by
  cases ready : obstruction k v old with
  | none => exact reuse_sound ok ready
  | some witness => simp [compose,ready,Option.or]

private theorem finite_cover (xs : List Nat) : ∃ ys : List Nat, ys.Nodup ∧ xs ⊆ ys := by
  induction xs with
  | nil => exact ⟨[],.nil,fun _ h => h⟩
  | cons i xs ih =>
    obtain ⟨ys,nd,cover⟩ := ih
    by_cases h : i ∈ ys
    · exact ⟨ys,nd,fun j mem => (List.mem_cons.mp mem).elim (fun eq => eq ▸ h) (fun p => cover p)⟩
    · exact ⟨i::ys,List.nodup_cons.mpr ⟨h,nd⟩,fun j mem =>
        (List.mem_cons.mp mem).elim (fun eq => eq ▸ List.mem_cons_self) (fun p => List.mem_cons_of_mem _ (cover p))⟩

/-- A failed inclusion test has an execution witness. After the old release,
    a newly permitted submitter presents genuine grants. The physical ledger
    rejects the very admission accepted by an unchecked installation. -/
theorem changed_admission {f : Resource} {k : Kind} {old added : List Route} {b : Route} {q : Key}
    (guarded : ∀ a ∈ old, a.sites ≠ []) (extra : b ∈ added)
    (uncovered : ∀ a ∈ old, ¬Includes a b) (tag : k q = some b.kind) :
    ∃ ops s retired next, run f k old {} ops = some s ∧ s.ledger = {} ∧
      obstruction k s.view old = none ∧ obstruction k s.view (old ++ added) ≠ none ∧
      advance f k old s (.physical (.release f)) = some retired ∧
      advance f k (old ++ added) retired (.physical (.admit q)) = some next ∧
      ¬∃ l, Lifetime.Step (focusLoans f k) retired.ledger (.admit q) l := by
  obtain ⟨sites,nd,cover⟩ := finite_cover (old.flatMap Route.sites ++ b.sites)
  let keys := fun (j : Nat) => if j ∈ b.sites then [q] else []
  let rows : Rows := sites.map fun j => (j,keys j)
  let s := recorded rows []
  have coveredOld (a : Route) (mem : a ∈ old) (i : Nat) (h : i ∈ a.sites) : i ∈ sites :=
    cover (List.mem_append_left _ (List.mem_flatMap.mpr ⟨a,mem,h⟩))
  have coveredNew (i : Nat) (h : i ∈ b.sites) : i ∈ sites := cover (List.mem_append_right _ h)
  have report (i : Nat) (h : i ∈ sites) : s.view.report i = some (keys i) := by
    simp [s,rows,recorded,Net.view,Gate.report,gateAt_map keys h]
  have clear : obstruction k s.view old = none := by
    apply (obstruction_exact ..).mpr
    intro a member
    obtain ⟨i,tail,eq⟩ := List.exists_cons_of_ne_nil (guarded a member)
    have site : i ∈ a.sites := eq ▸ List.mem_cons_self
    refine ⟨⟨i,site,by simp [report i (coveredOld a member i site)]⟩,?_⟩
    intro x candidate
    obtain ⟨kind_,_,held⟩ := (possible_iff ..).mp candidate
    have get (j : Nat) (mem : j ∈ a.sites) : x ∈ keys j :=
      held j mem _ (report _ (coveredOld a member j mem))
    have eqKey : x = q := by
      have h := get i site
      by_cases inside : i ∈ b.sites
      · simpa [keys,inside] using h
      · simp [keys,inside] at h
    subst x
    refine uncovered a member ⟨Option.some.inj (kind_.symm.trans tag),fun j h => ?_⟩
    by_cases inside : j ∈ b.sites
    · exact inside
    · have := get j h; simp [keys,inside] at this
  have holds (i : Nat) (hi : i ∈ b.sites) : q ∈ (s.gates i).pins := by
    simp [s,rows,recorded,gateAt_map keys (coveredNew i hi),keys,hi]
  have notClear : obstruction k s.view (old ++ added) ≠ none := by
    intro ready
    apply ((obstruction_exact ..).mp ready b (List.mem_append_right _ extra)).2 q
    apply (possible_iff ..).mpr
    refine ⟨tag,by simp [s,recorded,Net.view],?_⟩
    intro i hi ks found
    rw [report i (coveredNew i hi)] at found
    cases found
    simp [keys,hi]
  have ad : eligible (old ++ added) k s.gates q := by
    simp [eligible,tag,grants]; exact Or.inr ⟨b,extra,rfl,holds⟩
  have uniqueRows : (rows.map Prod.fst).Nodup := by simpa [rows,List.map_map,Function.comp_def] using nd
  obtain ⟨ops,ran,_⟩ := realize_receipts f k old rows [] uniqueRows
  let retired := {s with ledger := {s.ledger with retired := [f]}}
  let next_ := {retired with ledger := {retired.ledger with issued := [q], live := [q]}}
  refine ⟨ops,s,retired,next_,ran,rfl,clear,notClear,?_,?_,?_⟩
  · simp only [advance,clear]
    rfl
  · simp [advance,retired,next_,s,recorded] at ad ⊢
    exact ad
  · rintro ⟨l,step⟩
    cases step with
    | admit _ available => exact available f (by simp [focusLoans,tag]) List.mem_cons_self

/-- The static decision exactly characterizes reuse at every possible view for
    a fixed interpretation that can issue at least one key per new class. -/
theorem reuse_exact (f : Resource) (k : Kind) (old added : List Route)
    (inhabited : ∀ b ∈ added, ∃ q, k q = some b.kind) :
    reusable old added = true ↔ ∀ v, obstruction k v old = none → obstruction k v (old ++ added) = none := by
  refine ⟨fun ok _ h => reuse_sound ok h,?_⟩
  intro universal
  apply Classical.byContradiction
  intro no
  have bad : ¬((∃ a ∈ old, a.sites = []) ∨ ∀ b ∈ added, ∃ a ∈ old, Includes a b) :=
    fun yes => no (decide_eq_true yes)
  obtain ⟨noBare,missing⟩ := not_or.mp bad
  simp only [Classical.not_forall,not_exists] at missing
  obtain ⟨b,member,gap⟩ := missing
  obtain ⟨q,tag⟩ := inhabited b member
  have witness := changed_admission (f:=f) (old:=old) (fun a h e => noBare ⟨a,h,e⟩) member
    (fun a h inc => gap a ⟨h,inc⟩) tag
  obtain ⟨_,s,_,_,_,_,ready,conflict,_⟩ := witness
  exact conflict (universal s.view ready)

end Koto.LoanAuthority
