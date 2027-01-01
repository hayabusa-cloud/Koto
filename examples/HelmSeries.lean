import HelmRound

/-! Extract the communication schedule from changing local pairs.
The specification advances in rounds. The implementation may run
arbitrarily far ahead on any available edge. -/
namespace Koto.HelmSeries
open HelmHead HelmCell HelmTrace HelmJoin HelmLive HelmPair HelmRound HelmContract

variable {I X Y R : Type} [DecidableEq I] (p : Program I X Y R)
  (cap : Wire I Unit → Nat)

structure Match (p : Program I X Y R) (cap : Wire I Unit → Nat) (n : Nat) : Prop where
  back : ∀ i, p.peer n (p.peer n i) = i
  other : ∀ i, p.sends n (p.peer n i) = !p.sends n i
  space : ∀ i, p.sends n i → 0 < cap (i,p.peer n i,())

def senders (n : Nat) (all : List I) := all.filter (p.sends n)

variable {n : Nat}

omit [DecidableEq I] in
theorem inside (xs : List I) (k) :
    k ∈ seats p n xs ↔ ∃ i, i ∈ xs ∧ (k = i ∨ k = p.peer n i) := by
  induction xs with
  | nil => simp [seats]
  | cons i xs ih => simp only [seats,List.mem_cons,ih]; grind

omit [DecidableEq I] in
theorem derive (h : Match p cap n) (all : List I) (full : ∀ i, i ∈ all) (nd : all.Nodup) :
    Valid p n cap (senders p n all) ∧ ∀ i, i ∈ seats p n (senders p n all) := by
  have opp (i) (a : p.sends n i) : p.sends n (p.peer n i) = false := by rw [h.other,a]; rfl
  constructor
  · constructor
    · have good (xs : List I) (d : xs.Nodup) (s : ∀ i, i ∈ xs → p.sends n i) :
          (seats p n xs).Nodup := by
        induction xs with
        | nil => exact .nil
        | cons i xs ih =>
          obtain ⟨no,tail⟩ := List.nodup_cons.mp d
          have a := s i (by simp)
          have b := opp _ a
          have m (j) (e : j ∈ xs) := s j (by simp [e])
          rw [seats,List.nodup_cons,List.nodup_cons]
          refine ⟨?_,?_,ih tail m⟩
          · rw [List.mem_cons,inside]
            rintro (eq|⟨j,u,rfl|eq⟩)
            · rw [← eq,a] at b; contradiction
            · exact no u
            have y := opp _ (m j u)
            rw [← eq,a] at y; contradiction
          rw [inside]
          rintro ⟨j,u,eq|eq⟩
          · rw [eq,m j u] at b; contradiction
          have e := congrArg (p.peer n) eq
          rw [h.back,h.back] at e
          exact no (e.symm ▸ u)
      exact good _ (nd.filter _) fun _ e => (List.mem_filter.mp e).2
    intro i m
    have b := (List.mem_filter.mp m).2
    exact ⟨⟨b,opp _ b,h.back i⟩,h.space _ b⟩
  intro i
  rw [inside]
  cases b : p.sends n i with
  | true => exact ⟨i,List.mem_filter.mpr ⟨full i,b⟩,.inl rfl⟩
  | false => exact ⟨p.peer n i,List.mem_filter.mpr ⟨full _,by rw [h.other,b]; rfl⟩,.inr (h.back i).symm⟩

variable (all : List I) (z : I → R)

def states : Nat → I → R
  | 0 => z
  | k+1 => advance p k (states k)

def log : Nat → List (I × Act I Unit X Y)
  | 0 => []
  | k+1 => log k ++ epoch p k (states p z k) (senders p k all)

def answers (i : I) : Nat → List Y
  | 0 => []
  | k+1 => answers i k ++ [(result p k (states p z k) i).1]

variable (ok : ∀ k, Match p cap k) (full : ∀ i, i ∈ all) (nd : all.Nodup)
include ok full nd

theorem witness (k : Nat) :
    Run (compile cap (lower p)) (beginAt 0 z) (log p all z k) (beginAt k (states p z k)) := by
  induction k with
  | zero => exact .nil _
  | succ k ih =>
    obtain ⟨a,b⟩ := derive p cap (ok k) all full nd
    exact append ih (wave _ _ _ _ _ a b)

theorem observe (i : I) (k : Nat) :
    out reveal i (log p all z k) = answers p z i k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    obtain ⟨a,b⟩ := derive p cap (ok k) all full nd
    rw [log,answers,← ih,← response _ _ _ _ a b i]
    simp [out,view]

omit ok full nd [DecidableEq I] in
theorem size (i : I) (k) : (answers p z i k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [answers,ih]

theorem safe {xs u} (e : Run (compile cap (lower p)) (beginAt 0 z) xs u) (i : I) :
    out reveal i xs <+: answers p z i (out reveal i xs).length := by
  let m := (out reveal i xs).length
  obtain ⟨rs,qs,_,_,_,q,_⟩ := join (laws _ _) (witness p cap all z ok full nd m) e
  have eq := congrArg (List.filterMap reveal) (same q i)
  have ext : out reveal i xs ++ out reveal i rs = out reveal i (log p all z m) ++ out reveal i qs := by
    simpa only [out,view,List.filterMap_append] using eq
  rw [observe p cap all z ok full nd] at ext
  rw [List.prefix_iff_eq_take]
  have a := congrArg (List.take m) ext
  rw [List.take_append_of_le_length (Nat.le_refl _),List.take_append_of_le_length
    (Nat.le_of_eq (size p z i m).symm)] at a
  exact (List.take_length (l:=out reveal i xs)).symm.trans a


omit ok full nd in
def observes (k : Nat) : Test I (Act I Unit X Y) where
  met xs := ∀ i, answers p z i k <+: out reveal i xs
  stable := by
    intro xs ys e h i
    simp only [out,← same e i]
    exact h i
  later := by
    intro xs h ys i
    have v : out reveal i (xs ++ ys) = out reveal i xs ++ out reveal i ys := by simp [out,view]
    rw [v]
    exact (h i).trans (List.prefix_append _ _)

/-- Simultaneous attainment. A single fair execution eventually
contains the source prefix for every participant at once. -/
theorem live (a : Stream (compile cap (lower p))) (fair : Fair a)
    (init : a.state 0 = beginAt 0 z) (start : a.history 0 = []) (k : Nat) :
    ∃ l, ∀ i, answers p z i k <+: out reveal i (a.history l) := by
  have h : ∃ n, Within (observes p z k) (compile cap (lower p)) (a.state 0) (a.history 0) n := by
    rw [init,start]
    refine ⟨_,_,_,witness _ _ all _ ok full nd k,?_,Nat.le_refl _⟩
    intro i
    rw [List.nil_append,observe p cap all z ok full nd]
    exact List.prefix_refl _
  obtain ⟨l,_,m⟩ := (eventual (laws _ _) a fair 0).mp h
  exact ⟨l,m⟩

end Koto.HelmSeries
