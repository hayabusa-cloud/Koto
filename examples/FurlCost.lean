import FurlRun

/-! Tight work accounting at successful FIFO operations. Capacities
may differ by queue. A temporarily full queue never prevents the
oldest missing offer and an available head never needs spare space. -/
namespace Koto.FurlCost
open FurlFlow FurlHead FurlQueue FurlEvent FurlRun RippleCut FurlEvent.Action

variable {P X : Type} {f : Flow} {p : Nat → P} {w : Nat → P → Prop} {x : Nat → X}
  {c t : Cut} {q u : FIFO P X} {es : List Action} {ys : List (P × X)}

def Prefix (n : Nat) (c : Cut) := c.next ≤ n ∧ ∀ i, c.sent i → i < n

def Enabled (f : Flow) (p : Nat → P) (w : Nat → P → Prop) (n : Nat)
    (cap : P → Nat) (c : Cut) (q : FIFO P X) :=
  (∃ i, i < n ∧ Can f c i ∧ (q (p i)).length < cap (p i)) ∨
  ∃ r v vs, w c.next r ∧ q r = v :: vs

theorem once (n) (e : Steps (dep f) (events start) es (events t)) (a : Prefix n t) :
    es.length ≤ 2*n ∧ (t = beginAt n → es.length = 2*n) := by
  have len : (pool n).length = 2*n := by simp [pool,Nat.two_mul]
  have l : es ⊆ pool n := by
    intro b m
    have g := ((items e _).mp m).1
    rw [covered]
    cases b with
    | offer i => exact a.2 i g
    | accept i => exact Nat.lt_of_lt_of_le g a.1
  have le := (RippleCut.once e).length_le_of_subset l
  rw [len] at le
  refine ⟨le,?_⟩
  rintro rfl
  have d : (pool n).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨List.pairwise_map.mpr (List.Pairwise.imp (fun _ => ?_) List.nodup_range),
      List.pairwise_map.mpr (List.Pairwise.imp (fun _ => ?_) List.nodup_range),?_⟩
    · exact fun eq => ‹_ ≠ _› (Action.offer.inj eq)
    · exact fun eq => ‹_ ≠ _› (Action.accept.inj eq)
    intro i g j h
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp g
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
    simp
  have l' : pool n ⊆ es := fun {i} h => (items e i).mpr ⟨(covered _ _).mp h,initialEmpty _⟩
  have := d.length_le_of_subset l'
  omega

variable [DecidableEq P]

theorem progress (h : Safe f p w) (m : Rep f p x c q) {n cap}
    (pos : ∀ r, 0 < cap r) (a : Prefix n c) :
    ¬ Enabled f p w n cap c q ↔ c = beginAt n := by
  constructor
  · intro blocked
    have e : c.next = n := by
      by_cases lt : c.next < n
      · exfalso
        apply blocked
        by_cases s : c.sent c.next
        · exact .inr ((ready h m).mp s)
        obtain ⟨eq,can⟩ := room h m s
        exact .inl ⟨_,lt,can,by rw [eq]; exact pos _⟩
      exact Nat.le_antisymm a.1 (Nat.le_of_not_gt lt)
    have eq : c.sent = (· < n) :=
      funext fun i => propext ⟨a.2 i,fun v => m.legal.consumed _ (e.symm ▸ v)⟩
    cases c
    simp_all [beginAt]
  rintro rfl (⟨i,lt,g,_⟩|b)
  · exact g.1 lt
  exact Nat.lt_irrefl n ((ready h m).mpr b)

theorem sequence (r : Exec f p w x c q es ys t u) :
    c.next ≤ t.next ∧ receipts p x es =
      (List.range' c.next (t.next-c.next)).map (fun j => (p j,x j)) := by
  induction r with
  | nil => simp [receipts]
  | issue _ _ ih => exact ih
  | @read c q b v vs es ys t u _ _ _ ih =>
    have lt : c.next+1 ≤ t.next := ih.1
    refine ⟨by omega,?_⟩
    rw [receipts,ih.2,show t.next-c.next = (t.next-(c.next+1))+1 by omega,
      List.range'_succ,List.map_cons]
    rfl

theorem maximal (h : Safe f p w) {n cap} (pos : ∀ r, 0 < cap r)
    (r : Exec f p w x start (fun _ => []) es ys t u) (a : Prefix n t)
    (stop : ¬ Enabled f p w n cap t u) :
    es.length = 2*n ∧ ys = (List.range n).map (fun j => (p j,x j)) ∧ u = fun _ => [] := by
  obtain ⟨s,b,m⟩ := forward h (FurlQueue.empty _) r
  have eq := (progress h m pos a).mp stop
  refine ⟨(once _ s a).2 eq,?_,?_⟩
  · rw [b,(sequence r).2,eq,List.range_eq_range']
    rfl
  subst t
  funext i
  obtain ⟨l,e,_,v⟩ := m.fifo i
  cases l with
  | nil => exact e
  | cons j tail =>
    have g := ((v j).mp (by simp)).1
    exact False.elim (Nat.not_le_of_gt g.1 g.2)

end Koto.FurlCost
