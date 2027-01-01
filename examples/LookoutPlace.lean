import LookoutCompiler

/-! The deployment problem is to choose one site before discovering
the private replies. Allow arbitrary samples, tariff matrices and ties. -/
namespace Koto.Lookout

variable {W I R Y Z : Type} {P B : W → Prop} {a : W → I → R} {f : W → Y}
  {w v : W} {i : I} {xs ys : List I}

variable {D : Type} {m : Machine I R Y}

theorem footprint (best : Best P a f m) (p : P w) (r : Run m (a w) m.start xs (f w)) :
    xs.Nodup ∧ ∀ i, i ∈ xs ↔ Need P a f w i := by
  obtain ⟨ys,t,n,b⟩ := least.mp best w p
  obtain ⟨rfl,_⟩ := r.replay t (fun _ _ => rfl)
  exact ⟨n,fun j => ⟨b j,fun h => h _ (r.cert best.1)⟩⟩

/-- A finite observation validates a decision against *all* admissible
updates consistent with it exactly when it covers the actual read set. -/
theorem barrier (best : Best P a f m) (p : P w)
    (r : Run m (a w) m.start xs (f w)) : Cert P a f w ys ↔ xs ⊆ ys :=
  ⟨fun c i b => ((footprint best p r).2 i).mp b ys c,(r.cert best.1).more⟩

/-- Project the source read set onto the missing portion after any valid
finite cache transfer. No assumption on which policy made the cache. -/
theorem migrate (best : Best P a f m) (p : P w) (r : Run m (a w) m.start xs (f w))
    (kept : List I) (eq : Agree a v w kept) :
    ∃ n, Best (cache P a v kept) a f n ∧
      ∀ zs, Run n (a w) n.start zs (f w) →
        zs.Nodup ∧ ∀ i, i ∈ zs ↔ i ∈ xs ∧ i ∉ kept := by
  have h := (derivation (f w)).mpr ⟨m,best⟩
  obtain ⟨n,c⟩ := (derivation (f w)).mp (h.resume v kept)
  refine ⟨n,c,?_⟩
  intro zs t
  obtain ⟨nd,b⟩ := footprint c ⟨p,eq⟩ t
  refine ⟨nd,?_⟩
  intro j
  rw [b,needCache (h.1 _ p) eq,(footprint best p r).2 j]

def chooseSite (score : D → Nat) (home : D) : List D → D
  | [] => home
  | d :: ds =>
    let rest := chooseSite score home ds
    if score d ≤ score rest then d else rest

theorem choice (score : D → Nat) (home : D) (ds : List D) :
    chooseSite score home ds ∈ home :: ds ∧
    ∀ d, d ∈ home :: ds → score (chooseSite score home ds) ≤ score d := by
  induction ds with
  | nil => simp [chooseSite]
  | cons v ds ih =>
    have sub (d) (h : d ∈ home :: ds) : d ∈ home :: v :: ds := by
      simp only [List.mem_cons] at *
      exact h.imp_right Or.inr
    rw [chooseSite]
    split
    next h =>
      refine ⟨by simp,?_⟩
      intro d m
      rcases List.mem_cons.mp m with rfl | t
      · exact Nat.le_trans h (ih.2 _ List.mem_cons_self)
      rcases List.mem_cons.mp t with rfl | t
      · exact Nat.le_refl _
      exact Nat.le_trans h (ih.2 d (List.mem_cons_of_mem _ t))
    next h =>
      refine ⟨sub _ ih.1,?_⟩
      intro d m
      rcases List.mem_cons.mp m with rfl | t
      · exact ih.2 _ List.mem_cons_self
      rcases List.mem_cons.mp t with rfl | t
      · omega
      exact ih.2 d (List.mem_cons_of_mem _ t)

def expense (price : D → W → I → Nat) (trace : W → List I) (sample : List W) (d : D) :=
  (sample.map (fun u => cost (price d u) (trace u))).sum

/-- Joint optimum against *different* code at a different fixed site,
for the same publicly weighted workload. No run-time oracle for placement. -/
theorem placement (best : Best P a f m) (sample : List W) (valid : ∀ u, u ∈ sample → P u)
    (price : D → W → I → Nat) (trace : W → List I)
    (run : ∀ u, u ∈ sample → Run m (a u) m.start (trace u) (f u))
    (home : D) (ds : List D) (d : D) (mem : d ∈ home :: ds)
    (n : Machine I R Y) (correct : Correct P a f n) (other : W → List I)
    (alt : ∀ u, u ∈ sample → Run n (a u) n.start (other u) (f u)) :
    expense price trace sample (chooseSite (expense price trace sample) home ds) ≤
      expense price other sample d := by
  apply Nat.le_trans ((choice (expense price trace sample) home ds).2 d mem)
  induction sample with
  | nil => exact Nat.le_refl _
  | cons u sample ih =>
    simp only [expense,List.map_cons,List.sum_cons]
    exact Nat.add_le_add
      (best.2 u (valid _ List.mem_cons_self) _ (run _ List.mem_cons_self) n correct _
        (alt _ List.mem_cons_self) _)
      (ih (fun v b => valid v (List.mem_cons_of_mem _ b))
        (fun v b => run v (List.mem_cons_of_mem _ b))
        (fun v b => alt v (List.mem_cons_of_mem _ b)))

end Koto.Lookout
