import Proof.TransportOwnership

namespace Koto.Port.Transport

def observe : Event → Option Nat
  | .call r => some r
  | _ => none

def direct (xs : List Nat) (r : Nat) := xs.set r (xs[r]?.getD 0 + 1)

/-- The direct per-role driver has no delivery or route instructions. -/
def projects (s t : State) (es : List Event) :=
  (es.filterMap observe).foldl direct s.pc = t.pc

private theorem passed (p : Prop) [Decidable p] : (∃ x, guard p = some x) ↔ p := by
  by_cases h : p <;> simp [guard,h]

theorem single {p : Program} {s t : State} {e : Event}
    (h : step p s e = some t) :
    projects s t [e] ∧ (s.consumed.Nodup → t.consumed.Nodup) := by
  cases e with
  | call r =>
    simp only [step,invoke,bind,Option.bind_eq_some_iff] at h
    obtain ⟨i,hi,⟨row,hr,op,ho,h⟩⟩ := h
    cases op <;> simp [Option.bind_eq_some_iff,passed] at h
    · subst t; simp [projects,observe,direct,hi]
    · subst t; simp [projects,observe,direct,hi,issue]
    · obtain ⟨⟨_,no⟩,rfl⟩ := h
      simp [projects,observe,direct,hi,no]
  | retry a =>
    simp [step,bind,Option.bind_eq_some_iff] at h
    obtain ⟨_,_,rfl⟩ := h
    exact ⟨rfl,id⟩
  | arrive a v | settle a | drop a | switch ks =>
    simp only [step] at h
    split at h <;> cases h <;> exact ⟨rfl,id⟩

theorem simulation {p : Program} {s t : State} {es : List Event}
    (h : run p s es = some t) :
    projects s t es ∧ (s.consumed.Nodup → t.consumed.Nodup) := by
  induction es generalizing s with
  | nil => simp [run] at h; subst t; simp [projects]
  | cons e es ih =>
    obtain ⟨u,he,hu⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨first,unique⟩ := single he
    obtain ⟨rest,valid⟩ := ih hu
    refine ⟨?_,fun h => valid (unique h)⟩
    unfold projects at *
    rw [show e :: es = [e] ++ es from rfl,List.filterMap_append,List.foldl_append,first,rest]

theorem receive {p : Program} {s t : State} {r i : Nat} {v : Packet}
    (atPC : s.pc[r]? = some i) (atCall : (p[r]?.bind fun row => row[i]?) = some (.receive v))
    (ok : step p s (.call r) = some t) :
    v ∈ s.seen ∧ v.edge ∉ s.consumed ∧ t.consumed = v.edge :: s.consumed := by
  obtain ⟨row,hrow,hcall⟩ := Option.bind_eq_some_iff.mp atCall
  simp [step,invoke,atPC,hrow,hcall,bind,Option.bind_eq_some_iff,passed] at ok
  obtain ⟨⟨a,b⟩,rfl⟩ := ok
  exact ⟨a,b,rfl⟩

theorem custody {plan : Schedule} {rows : List Cut.Row} {es : List Event} {t : State}
    (ok : replay plan rows es = some t) : valid t := by
  simp [replay,bind,Option.bind_eq_some_iff,passed] at ok
  obtain ⟨p,_,run,_⟩ := ok
  exact unique run

theorem exact {plan : Schedule} {rows : List Cut.Row} {es : List Event} {t : State}
    (ok : replay plan rows es = some t) :
    t.pc = Cut.positions rows ∧ t.consumed.Nodup ∧
      ∃ p, program plan rows = some p ∧ projects (start p) t es := by
  simp [replay,bind,Option.bind_eq_some_iff,passed] at ok
  obtain ⟨p,hp,run,eq⟩ := ok
  exact ⟨eq,(simulation run).2 (by simp [start]),p,hp,(simulation run).1⟩

/-- The committed call metric is unchanged even if the provider must
issue extra physical copies. It excludes unsuccessful endpoint polls. -/
theorem call_cost {p : Program} {s t : State} {es : List Event}
    (h : run p s es = some t) :
    t.pc.sum = s.pc.sum + (es.filterMap observe).length := by
  induction es generalizing s with
  | nil => simp [run] at h; simp [← h]
  | cons e es ih =>
    obtain ⟨u,he,hu⟩ := Option.bind_eq_some_iff.mp h
    have eq := (single he).1
    rw [ih hu,← show [e] ++ es = e :: es from rfl,List.filterMap_append,List.length_append]
    suffices a : u.pc.sum = s.pc.sum + ([e].filterMap observe).length by omega
    unfold projects at eq
    rw [← eq]
    cases e with
    | call r =>
      simp only [step,invoke,bind,Option.bind_eq_some_iff] at he
      obtain ⟨i,hi,_⟩ := he
      simp [observe,direct,hi]
      clear eq
      have add : ∀ (xs : List Nat) j, xs[j]? = some i →
          (xs.set j (i+1)).sum = xs.sum + 1 := by
        intro xs
        induction xs with
        | nil => simp
        | cons x xs ind =>
          intro j
          cases j with
          | zero => simp; intro e; omega
          | succ j =>
            intro e
            have z := ind j (by simpa using e)
            simp only [List.set_cons_succ,List.sum_cons]
            omega
      exact add s.pc r hi
    | _ => exact (Nat.add_zero _).symm

theorem substitution {plan : Schedule} {rows : List Cut.Row} {xs ys : List Event}
    {s t : State} (a : replay plan rows xs = some s) (b : replay plan rows ys = some t) :
    s.pc = t.pc ∧ (xs.filterMap observe).length = (ys.filterMap observe).length := by
  simp [replay,bind,Option.bind_eq_some_iff,passed] at a b
  obtain ⟨_,_,h,e⟩ := a
  obtain ⟨_,_,g,d⟩ := b
  have u := call_cost h
  have v := call_cost g
  simp [start,e,d] at u v
  exact ⟨e.trans d.symm,u.symm.trans v⟩

end Koto.Port.Transport
