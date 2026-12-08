import Proof.Lifetime

/-! A physical binding gives each borrowing operation alternative sets of
    required permissions. A sealed site reports the request identities that
    can still use its earlier grants. A single request must satisfy a whole
    alternative, including every reported site on that alternative. -/
namespace Koto.LoanAuthority
open Lifetime (Key)

structure Route where
  kind : Nat
  sites : List Nat
  deriving DecidableEq, Repr

abbrev Kind := Key → Option Nat

structure View where
  report : Nat → Option (List Key)
  finished : Key → Bool

def View.permits (v : View) (q : Key) (site : Nat) : Bool :=
  match v.report site with
  | none => true
  | some keys => decide (q ∈ keys)

def possible (kind : Kind) (v : View) (r : Route) (q : Key) : Bool :=
  kind q == some r.kind && !v.finished q && r.sites.all (v.permits q)

inductive Obstacle where
  | fresh
  | named (q : Key)
  deriving DecidableEq, Repr

/-- A reported participant on the route supplies a finite candidate list.
    With none, the route remains open even to a fresh request identity. -/
def inspect (kind : Kind) (v : View) (r : Route) : Option Obstacle :=
  match r.sites.findSome? v.report with
  | none => some .fresh
  | some keys => (keys.find? (possible kind v r)).map .named

def obstruction (kind : Kind) (v : View) (routes : List Route) : Option (Route × Obstacle) :=
  routes.findSome? fun r => (inspect kind v r).map (r, ·)

theorem possible_iff (kind : Kind) (v : View) (r : Route) (q : Key) :
    possible kind v r q = true ↔ kind q = some r.kind ∧ v.finished q = false ∧
      ∀ s ∈ r.sites, ∀ ks, v.report s = some ks → q ∈ ks := by
  simp only [possible, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', List.all_eq_true, and_assoc]
  apply and_congr_right; intro _
  apply and_congr_right; intro _
  constructor
  · intro all s mem ks rows
    simpa [View.permits, rows] using all s mem
  · intro all s mem
    cases rows : v.report s with
    | none => simp [View.permits, rows]
    | some ks => simpa [View.permits, rows] using all s mem ks rows

private theorem selected_report {v : View} {r : Route} {ks : List Key}
    (selected : r.sites.findSome? v.report = some ks) :
    ∃ s ∈ r.sites, v.report s = some ks := by
  obtain ⟨left,s,right,eq,atSite,_⟩ := List.findSome?_eq_some_iff.mp selected
  exact ⟨s, eq ▸ List.mem_append_right _ List.mem_cons_self, atSite⟩

theorem inspect_exact (kind : Kind) (v : View) (r : Route) :
    inspect kind v r = none ↔ (∃ s ∈ r.sites, (v.report s).isSome) ∧
      ∀ q, possible kind v r q ≠ true := by
  cases sel : r.sites.findSome? v.report with
  | none =>
    have all := List.findSome?_eq_none_iff.mp sel
    constructor
    · simp [inspect, sel]
    · rintro ⟨⟨g, mem, seen⟩, _⟩
      simp [all g mem] at seen
  | some keys =>
    obtain ⟨s,mem,atSite⟩ := selected_report sel
    have hit : ∃ s ∈ r.sites, (v.report s).isSome := ⟨s, mem, by simp [atSite]⟩
    have inside : ∀ q, possible kind v r q = true → q ∈ keys :=
      fun q yes => ((possible_iff ..).mp yes).2.2 s mem keys atSite
    simp only [inspect, sel, Option.map_eq_none_iff, List.find?_eq_none, hit, true_and]
    exact ⟨fun no q yes => no q (inside q yes) yes, fun no q _ => no q⟩

theorem obstruction_exact (kind : Kind) (v : View) (routes : List Route) :
    obstruction kind v routes = none ↔ ∀ r ∈ routes,
      (∃ s ∈ r.sites, (v.report s).isSome) ∧ ∀ q, possible kind v r q ≠ true := by
  simp [obstruction, List.findSome?_eq_none_iff, inspect_exact]

theorem fresh_exact (kind : Kind) (v : View) (r : Route) :
    inspect kind v r = some .fresh ↔ ∀ s ∈ r.sites, v.report s = none := by
  cases sel : r.sites.findSome? v.report with
  | none => exact ⟨fun _ => List.findSome?_eq_none_iff.mp sel, fun _ => by simp [inspect, sel]⟩
  | some keys =>
    obtain ⟨s, mem, atSite⟩ := selected_report sel
    constructor
    · cases h : keys.find? (possible kind v r) <;> simp [inspect, sel, h]
    · intro all
      simp [all s mem] at atSite

theorem named_possible {kind : Kind} {v : View} {r : Route} {q : Key}
    (h : inspect kind v r = some (.named q)) : possible kind v r q = true := by
  unfold inspect at h
  split at h
  · cases h
  · rename_i keys _
    cases eq : keys.find? (possible kind v r) with
    | none => simp [eq] at h
    | some k =>
      simp [eq] at h
      exact h ▸ List.find?_some eq

theorem obstruction_mem {kind : Kind} {v : View} {routes : List Route} {r : Route} {w : Obstacle}
    (hit : obstruction kind v routes = some (r,w)) : r ∈ routes ∧ inspect kind v r = some w := by
  obtain ⟨left,a,right,eq,found,_⟩ := List.findSome?_eq_some_iff.mp hit
  cases localResult : inspect kind v a <;> simp_all

/-- Adding immutable seal reports and learning terminal or withdrawal facts
    can only exclude more borrowers. A clear decision persists. -/
structure Extends (old new : View) : Prop where
  seals : ∀ s ks, old.report s = some ks → new.report s = some ks
  finished : ∀ q, old.finished q = true → new.finished q = true

theorem stable {kind : Kind} {v w : View} {routes : List Route}
    (ready : obstruction kind v routes = none) (more : Extends v w) : obstruction kind w routes = none := by
  apply (obstruction_exact ..).mpr
  intro r mem
  obtain ⟨⟨s,site,reported⟩,impossible⟩ := (obstruction_exact ..).mp ready r mem
  obtain ⟨ks,atSite⟩ := Option.isSome_iff_exists.mp reported
  refine ⟨⟨s,site,by simp [more.seals s ks atSite]⟩, ?_⟩
  intro q candidate
  obtain ⟨typed,undone,held⟩ := (possible_iff ..).mp candidate
  apply impossible q ((possible_iff ..).mpr ⟨typed, ?_, ?_⟩)
  · cases old : v.finished q
    · rfl
    · have := more.finished q old; simp_all
  · exact fun g h xs atG => held g h xs (more.seals g xs atG)

theorem compose (kind : Kind) (v : View) (a b : List Route) :
    obstruction kind v (a ++ b) = (obstruction kind v a).or (obstruction kind v b) := by
  simp only [obstruction, List.findSome?_append]

end Koto.LoanAuthority
