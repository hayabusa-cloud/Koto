import KeelRead

/-! A reader may branch on every earlier reply. The generated reader
charges each necessary cell once, including the initial total query. -/
namespace Koto.KeelTrace
open KeelCode KeelCut KeelRead

variable {X A : Type} {n i k : Nat} {g : Goal} {s t : World X} {f : Board X}

inductive Reader (X A : Type) where
  | done (a : A)
  | load (k : Nat) (next : X → Reader X A)

def run (get : Nat → X) : Reader X A → List Nat × A
  | .done a => ([],a)
  | .load j r =>
    let z := run get (r (get j))
    (j::z.1,z.2)

theorem replay (r : Reader X A) (a b : World X)
    (same : ∀ j, j ∈ (run a r).1 → a j = b j) : run a r = run b r := by
  induction r with
  | done => rfl
  | load j r ih =>
    simp only [run,List.mem_cons] at same
    have eq := same j (.inl rfl)
    have h := ih (a j) fun l e => same _ (.inr e)
    rw [run,run,h,eq]

def support (n i : Nat) (g : Goal) := (List.range n).filter (needs n i g)
def probes (n i : Nat) (g : Goal) :=
  if i = n then support n i g else n :: support n i g

theorem member (hi : i ≤ n) : k ∈ probes n i g ↔ needs n i g k := by
  simp only [probes,support]
  split <;> simp only [List.mem_filter,List.mem_range,List.mem_cons,required] <;> grind

theorem once (n i : Nat) (g : Goal) : (probes n i g).Nodup := by
  have d : (support n i g).Nodup := List.nodup_range.sublist List.filter_sublist
  unfold probes
  split
  · exact d
  exact List.nodup_cons.mpr ⟨by simp [support],d⟩

def loadAll (ls : List Nat) (cache : World X) (finish : World X → A) : Reader X A :=
  match ls with
  | [] => .done (finish cache)
  | j::rest => .load j fun x => loadAll rest (fun l => if l = j then x else cache l) finish

def overlay (ls : List Nat) (cache get : World X) :=
  fun j => if j ∈ ls then get j else cache j

theorem loads (ls : List Nat) (cache get : World X) (finish : World X → A) :
    run get (loadAll ls cache finish) = (ls,finish (overlay ls cache get)) := by
  induction ls generalizing cache with
  | nil =>
    have h : overlay [] cache get = cache := by funext j; simp [overlay]
    rw [h]; rfl
  | cons j ls ih =>
    rw [loadAll,run,ih]
    have h : overlay ls (fun l => if l = j then get j else cache l) get =
        overlay (j::ls) cache get := by
      funext l
      simp only [overlay,List.mem_cons]
      split <;> split <;> grind
    rw [h]

abbrev Answer (X : Type) := X × (Nat → X)
abbrev Ask (X : Type) := X → Goal

def Answers (n : Nat) (d : Board X) (q : Ask X) (s : World X) (a : Answer X) :=
  a.1 = s n ∧ ∀ j, j ≤ n → q (s n) j → a.2 j = Value d s j

def build (p : Steps X) (n i : Nat) (q : Ask X) (b a : X) : Reader X (Answer X) :=
  let read := fun v => loadAll (support n i (q v)) (fun _ => v)
    (fun get => (v,decode p n i b a get))
  if i = n then read a else .load n read

def visits (r : X → X → Reader X (Answer X)) (i : Nat) (f : Board X) (s : World X) :=
  run (word f s) (r (s (i-1)) (s i))

theorem derives (p : Steps X) (hi : i ≤ n) (q : Ask X) (s : World X) :
    let a := visits (build p n i q) i (publish p n) s
    a.1 = probes n i (q (s n)) ∧ Answers n p.delta q s a.2 := by
  let get := word (publish p n) s
  let xs := support n i (q (s n))
  let cache := overlay xs (fun _ => s n) get
  have good : Seen p n i (q (s n)) s cache := by
    intro j need
    by_cases h : j = n
    · subst j; simp [cache,overlay,get,word,publish]
    have a : j ∈ xs := List.mem_filter.mpr ⟨List.mem_range.mpr
      (Nat.lt_of_le_of_ne (required.mp need).2.1 h),need⟩
    exact ite_eq_left a
  have ans : Answers n p.delta q s (s n, decode p n i (s (i-1)) (s i) cache) :=
    ⟨rfl,fun _ => correct p hi good⟩
  have final : word (publish p n) s n = s n := by simp [word,publish]
  by_cases h : i = n
  · subst i
    simp only [visits,build,probes,ite_true,loads]
    exact ⟨trivial,ans⟩
  · simp only [visits,build,probes,ite_eq_right h,run,final,loads]
    exact ⟨trivial,ans⟩

def Implements (n i : Nat) (d f : Board X) (q : Ask X)
    (r : X → X → Reader X (Answer X)) :=
  ∀ s, let a := visits r i f s
       (∀ j, j ∈ a.1 → 0 < j ∧ j ≤ n) ∧ Answers n d q s a.2

theorem implements (p : Steps X) (hi : i ≤ n) (q : Ask X) :
    Implements n i p.delta (publish p n) q (build p n i q) := by
  intro s
  have u := derives p hi q s
  refine ⟨?_,u.2⟩
  intro j m
  rw [u.1] at m
  have h := required.mp ((member hi).mp m)
  exact ⟨h.1,h.2.1⟩

theorem lower (fin : FiniteWords X) (alt : Varies X) (full : Full n f)
    {d : Board X} (diff : Difference d) (hi : i ≤ n) {q : Ask X}
    {r : X → X → Reader X (Answer X)} (ok : Implements n i d f q r) (s : World X) :
    probes n i (q (s n)) ⊆ (visits r i f s).1 := by
  intro k m
  obtain ⟨t,a,b,v⟩ := force fin alt full diff hi s ((member hi).mp m)
  by_cases l : k ∈ (visits r i f s).1
  · exact l
  exfalso
  have eq : visits r i f s = visits r i f t := by
    unfold visits
    rw [← a.1,← a.2]
    apply replay
    intro j seen
    obtain ⟨lo,up⟩ := (ok s).1 j seen
    exact b j lo up (fun e => l (e ▸ seen))
  have h := (ok s).2
  rw [eq] at h
  have u := (ok t).2
  have e := h.1.symm.trans u.1
  exact v ⟨e,fun j p y => (h.2 j p y).symm.trans (u.2 j p (e ▸ y))⟩

theorem optimal (p : Steps X) (fin : FiniteWords X) (alt : Varies X) (full : Full n f)
    (hi : i ≤ n) {q : Ask X} {r : X → X → Reader X (Answer X)}
    (ok : Implements n i p.delta f q r) (s : World X) :
    (visits (build p n i q) i (publish p n) s).1.length ≤ (visits r i f s).1.length := by
  rw [(derives p hi q s).1]
  exact (once _ _ _).length_le_of_subset (lower fin alt full (difference p) hi ok s)

end Koto.KeelTrace
