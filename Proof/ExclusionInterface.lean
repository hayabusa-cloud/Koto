import Proof.Exclusion

/-! A consumer can link these finite interfaces without opening either
issuer. Range IDs denote the same host exclusions on both sides. -/
namespace Koto.Exclusion

structure Interface where
  masked : List Nat
  requirements : List (List Nat)
  deriving DecidableEq, Repr

def Interface.allows (s : Interface) (p : Nat) := !s.masked.contains p

private theorem dual (gs : List (List Nat)) (ps : List Nat) :
    Hits gs ps ↔ ¬Issuer.Permitted gs (fun p => !ps.contains p) := by
  constructor
  · intro hit ⟨g,hg,absent⟩
    obtain ⟨p,pin,probe⟩ := hit g hg
    simpa [probe] using absent p pin
  · intro none g hg
    apply Classical.byContradiction
    intro missing
    apply none
    exact ⟨g,hg,fun p pin => by
      have absent : p ∉ ps := fun h => missing ⟨p,pin,h⟩
      simp [absent]⟩

private theorem minimal_hits (gs : List (List Nat)) (ps : List Nat) :
    Hits (Issuer.minimal gs) ps ↔ Hits gs ps := by
  rw [dual,dual,Issuer.minimal_exact]

def describe (es : List Entry) : Interface :=
  ⟨((independent es).flatMap Entry.pins).eraseDups, Issuer.minimal (needs es)⟩

def Interface.merge (l r : Interface) : Interface :=
  ⟨(l.masked++r.masked).eraseDups, Issuer.minimal
    (l.requirements.map (·.filter r.allows) ++ r.requirements.map (·.filter l.allows))⟩

structure Represents (i : Interface) (es : List Entry) : Prop where
  allows : ∀ p, i.allows p = usable es p
  accepts : ∀ ps, Hits i.requirements ps ↔ Hits (needs es) ps

theorem describe_correct (es : List Entry) : Represents (describe es) es := by
  refine ⟨?_,minimal_hits _⟩
  intro p
  apply Bool.eq_iff_iff.mpr
  simp [Interface.allows,describe,usable,occupied,List.mem_flatMap, List.any_eq_false]

private theorem filtered (gs : List (List Nat)) (f : Nat → Bool) (ps : List Nat) :
    Hits (gs.map (·.filter f)) ps ↔ Hits gs (ps.filter f) := by
  constructor
  · intro hit g member
    obtain ⟨p,h,hp⟩ := hit _ (List.mem_map_of_mem (f := fun g : List Nat => g.filter f) member)
    exact ⟨p,(List.mem_filter.mp h).1,List.mem_filter.mpr ⟨hp,(List.mem_filter.mp h).2⟩⟩
  · intro hit g member
    obtain ⟨orig,hm,rfl⟩ := List.mem_map.mp member
    obtain ⟨p,hp,h⟩ := hit orig hm
    exact ⟨p,List.mem_filter.mpr ⟨hp,(List.mem_filter.mp h).2⟩,(List.mem_filter.mp h).1⟩

theorem merge_correct {l r es fs} (left : Represents l es) (right : Represents r fs) :
    Represents (l.merge r) (es++fs) := by
  constructor
  · intro p
    have joined : (l.merge r).allows p = (l.allows p && r.allows p) := by
      apply Bool.eq_iff_iff.mpr
      simp [Interface.merge,Interface.allows,List.mem_append]
    rw [joined,left.allows,right.allows]
    simp [usable,occupied,independent,List.filter_append,List.any_append,Bool.not_or]
  · intro ps
    change Hits (Issuer.minimal _) _ ↔ _
    rw [minimal_hits,composition]
    have both (a b : List (List Nat)) : Hits (a++b) ps ↔ Hits a ps ∧ Hits b ps := by
      constructor
      · intro h
        exact ⟨fun g mem => h g (List.mem_append_left _ mem),fun g mem => h g (List.mem_append_right _ mem)⟩
      · intro ⟨ha,hb⟩ g mem
        exact (List.mem_append.mp mem).elim (ha g) (hb g)
    rw [both,filtered,filtered,left.accepts,right.accepts,funext left.allows,funext right.allows]

theorem requirements_independent (es : List Entry) :
    Issuer.Independent (describe es).requirements := Issuer.minimal_independent _

end Koto.Exclusion
