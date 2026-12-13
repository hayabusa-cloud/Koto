import Proof.Discovery

/-! A withdrawal and a publication may not overlap if the latter waits for
    the former. Count distinct events taking part in waits. The two sides
    admit separate optimality certificates, even for nonrectangular waits. -/
namespace Koto.Discovery

structure Batch where
  before : List Ticket
  updates : List Ticket

namespace Batch

def withdrawals (b : Batch) : List String :=
  (b.updates.filter (·.slot.isNone)).map Ticket.id

def publications (b : Batch) : List String :=
  (b.updates.filter (·.slot.isSome)).map Ticket.id

/-- A hidden withdrawal has taken effect. A hidden publication has yet to
    take effect. The original occupied offer under a new spare is redundant
    for boundaries. This list is for testing forcedness, never for dispatch. -/
def probe (b : Batch) (hidden : List String) : List Slot :=
  slots ((b.before.filter fun t => decide (t.id ∈ b.withdrawals → t.id ∉ hidden)) ++
    (b.updates.filter fun t => decide (t.id ∉ hidden)))

abbrev Waits := String → String → Prop

def Allows (b : Batch) (wait : Waits) (hidden : List String) : Prop :=
  ∀ a ∈ b.withdrawals, ∀ z ∈ b.publications, wait a z → a ∈ hidden ∨ z ∈ hidden

def Safe (b : Batch) (p : Policy) (wait : Waits) : Prop :=
  ∀ hidden, b.Allows wait hidden → Forced p (b.probe hidden)

def barrier (drop hold : List String) : Waits := fun a z => a ∈ drop ∧ z ∈ hold

abbrev Within (b : Batch) (wait : Waits) (drop hold : List String) :=
  ∀ a ∈ b.withdrawals, ∀ z ∈ b.publications, wait a z → barrier drop hold a z

abbrev Subset (a b : List String) := ∀ x ∈ a, x ∈ b

/-- Hiding additional changing rows cannot introduce an alternative peer. -/
theorem hide_more {b : Batch} {p : Policy} (apart : p.host ∉ p.accepts)
    {small large} (safe : Forced p (b.probe small)) (more : Subset small large) :
    Forced p (b.probe large) := by
  obtain ⟨cut, ⟨covers, keeps⟩, _⟩ := (forced_iff p _ apart).mp safe
  refine forced covers fun s hs => keeps s ?_
  simp only [probe, slots, List.mem_filterMap, List.mem_append, List.mem_filter,
    decide_eq_true_eq] at hs ⊢
  obtain ⟨t, h, ht⟩ := hs
  refine ⟨t, ?_, ht⟩
  rcases h with ⟨old, v⟩ | ⟨new, v⟩
  · exact .inl ⟨old, fun d h => v d (more _ h)⟩
  · exact .inr ⟨new, fun h => v (more _ h)⟩

/-- Both extreme rosters are permitted by *any* waits using only the
    indicated events. If both pass, one barrier suffices. -/
theorem extremes {b : Batch} {p : Policy} (apart : p.host ∉ p.accepts)
    {drop hold} (d : Subset drop b.withdrawals) (u : Subset hold b.publications) :
    (∃ wait, b.Within wait drop hold ∧ b.Safe p wait) ↔
      Forced p (b.probe drop) ∧ Forced p (b.probe hold) := by
  constructor
  · rintro ⟨wait, within, ok⟩
    exact ⟨ok drop fun a da z uz w => .inl (within a da z uz w).1,
      ok hold fun a da z uz w => .inr (within a da z uz w).2⟩
  · rintro ⟨left, right⟩
    refine ⟨barrier drop hold, fun _ _ _ _ w => w, fun h allowed => ?_⟩
    by_cases all : Subset drop h
    · exact hide_more apart left all
    · exact hide_more apart right fun z uz => Classical.byContradiction fun missing =>
        all fun a da => (allowed a (d a da) z (u z uz) ⟨da, uz⟩).resolve_right missing

theorem protect {b : Batch} {p : Policy} (apart : p.host ∉ p.accepts)
    {drop hold} (d : Subset drop b.withdrawals) (u : Subset hold b.publications)
    (left : Forced p (b.probe drop)) (right : Forced p (b.probe hold)) :
    b.Safe p (barrier drop hold) := by
  obtain ⟨_, sub, ok⟩ := (extremes apart d u).mpr ⟨left, right⟩
  exact fun h allowed => ok h fun a da z uz w => allowed a da z uz (sub a da z uz w)

structure Challenge where
  support : List String
  assignment : Assignment

/-- Permit only this support on the charged side. The other side and all
    standing offers remain available. -/
abbrev Refutes (b : Batch) (p : Policy) (side : List String) (c : Challenge) :=
  Legal p (b.probe (side.filter (· ∉ c.support))) c.assignment ∧
    c.assignment.first ≠ p.host

abbrev Separate (x y : Challenge) := ∀ a ∈ x.support, a ∉ y.support

abbrev Packing (b : Batch) (p : Policy) (side : List String) (cs : List Challenge) :=
  cs.Pairwise Separate ∧ ∀ c ∈ cs, b.Refutes p side c

private theorem count {cs : List Challenge} (disjoint : cs.Pairwise Separate)
    (charged : List String)
    (hit : ∀ c ∈ cs, ∃ a ∈ charged, a ∈ c.support) : cs.length ≤ charged.length := by
  induction cs generalizing charged with
  | nil => exact Nat.zero_le _
  | cons c tail ih =>
    obtain ⟨sep, rest⟩ := List.pairwise_cons.mp disjoint
    obtain ⟨a, ha, used⟩ := hit c (.head _)
    have less : (charged.filter (· ∉ c.support)).length < charged.length :=
      List.length_filter_lt_length_iff_exists.mpr ⟨a, ha, by simp [used]⟩
    apply Nat.lt_of_le_of_lt _ less
    refine ih rest _ fun x hx => ?_
    obtain ⟨y, hy, ins⟩ := hit x (.tail _ hx)
    exact ⟨y, List.mem_filter.mpr ⟨hy, by
      simp only [decide_eq_true_eq]
      exact fun h => sep x hx y h ins⟩, ins⟩

private theorem floor {b : Batch} {p : Policy} (apart : p.host ∉ p.accepts)
    {side cs} (cert : b.Packing p side cs)
    {charged} (incl : Subset charged side) (safe : Forced p (b.probe charged)) :
    cs.length ≤ charged.length := by
  apply count cert.1
  intro c hc
  apply Classical.byContradiction
  intro h
  obtain ⟨legal, diff⟩ := cert.2 c hc
  exact diff (hide_more apart safe (large := side.filter (· ∉ c.support))
    (fun a ha => List.mem_filter.mpr ⟨incl a ha, decide_eq_true fun used =>
      h ⟨a, ha, used⟩⟩) c.assignment legal)

theorem lower {b : Batch} {p : Policy} (apart : p.host ∉ p.accepts)
    {left right} (l : b.Packing p b.withdrawals left) (r : b.Packing p b.publications right)
    {wait drop hold} (d : Subset drop b.withdrawals) (u : Subset hold b.publications)
    (sub : b.Within wait drop hold) (ok : b.Safe p wait) :
    left.length ≤ drop.length ∧ right.length ≤ hold.length := by
  obtain ⟨hd, hu⟩ := (extremes apart d u).mp ⟨_, sub, ok⟩
  exact ⟨floor apart l d hd, floor apart r u hu⟩

end Batch
end Koto.Discovery
