import Proof.PortNative

/-! The static frame bound is attained by an execution. The forward
    direction allows arbitrary loans, stalls and worker changes. -/
namespace Koto.Port.Native.Frames

open Sequence (Resource)

def Pins (l : Lifetime.Loans) (c : Cursor) : Prop :=
  ∀ q ∈ c.ledger.live, ∀ r ∈ l q, r ∈ c.held

private def scan (c : Cursor) := c.rest.scanl update c.held

private theorem first (c : Cursor) : c.held ∈ scan c := by
  unfold scan
  cases c.rest <;> simp

private theorem release {l c d r} (h : relinquish l c r = some d) (ok : Pins l c) :
    d.held = c.held.erase r ∧ d.rest = c.rest ∧ Pins l d := by
  unfold relinquish at h
  simp only [bind,Option.bind_eq_some_iff] at h
  obtain ⟨_,_,_,step,eq⟩ := h
  cases eq
  cases Lifetime.advance_iff.mp step with
  | release clear _ =>
    refine ⟨rfl,rfl,fun q live s hs => ?_⟩
    have ne : s ≠ r := fun eq => clear q live (eq ▸ hs)
    exact (List.mem_erase_of_ne ne).mpr (ok q live s hs)

private theorem passed (p : Prop) [Decidable p] : (∃ x, guard p = some x) ↔ p := by
  by_cases h : p <;> simp [guard,h]

private theorem commit {l c d v} (h : poll l c true v = some d) (ok : Pins l c) :
    scan c = c.held :: scan d ∧ Pins l d := by
  unfold poll at h
  cases rest : c.rest with
  | nil => simp [rest] at h
  | cons op tail =>
    cases op <;> cases v <;> simp [rest,calls,bind,Option.bind_eq_some_iff,passed] at h
    case acquire.none | accept.none =>
      obtain ⟨_,rfl⟩ := h
      exact ⟨by simp [scan,rest,update],fun q h r hr => List.mem_cons_of_mem _ (ok q h r hr)⟩
    case delegate.none | release.none =>
      obtain ⟨held,code,pins⟩ := release (c := {c with rest := tail}) h ok
      exact ⟨by simp [scan,rest,held,code,update],pins⟩
    case close.none => subst d; exact ⟨by simp [scan,rest,update],ok⟩
    all_goals obtain ⟨_,rfl⟩ := h; exact ⟨by simp [scan,rest,update],ok⟩

private theorem step {l c e d} (h : advance l c e = some d) (ok : Pins l c) :
    (scan c = scan d ∨ scan c = c.held :: scan d) ∧ Pins l d := by
  cases e with
  | poll w yes v =>
    cases yes
    · rw [pending l c w v d h]
      exact ⟨.inl rfl,ok⟩
    simp [advance] at h
    obtain ⟨eq,pins⟩ := commit h.2 ok
    exact ⟨.inr eq,pins⟩
  | move w owner =>
    simp [advance] at h
    rw [← h.2]
    exact ⟨.inl rfl,ok⟩
  | host e =>
    cases e <;> simp [advance,bind,Option.bind_eq_some_iff,passed] at h
    case admit =>
      obtain ⟨available,_,a,rfl⟩ := h
      cases Lifetime.advance_iff.mp a
      refine ⟨.inl rfl,fun q live => ?_⟩
      rcases List.mem_cons.mp live with rfl | old
      · exact available
      · exact ok q old
    case result | cancel =>
      obtain ⟨_,a,rfl⟩ := h
      cases Lifetime.advance_iff.mp a
      exact ⟨.inl rfl,ok⟩
    case cqe q more =>
      obtain ⟨_,a,rfl⟩ := h
      cases Lifetime.advance_iff.mp a
      refine ⟨.inl rfl,fun k live => ok k ?_⟩
      cases more
      · exact (List.mem_filter.mp live).1
      · exact live

private theorem forward {l c es d} (h : run l c es = some d) (ok : Pins l c) :
    scan d ⊆ scan c ∧ Pins l d := by
  induction es generalizing c with
  | nil => cases h; exact ⟨List.Subset.refl _,ok⟩
  | cons e es ih =>
    obtain ⟨_,a,b⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨st,pins⟩ := step a ok
    obtain ⟨sub,last⟩ := ih b pins
    refine ⟨?_,last⟩
    rcases st with eq | eq <;> rw [eq]
    · exact sub
    · exact fun _ m => List.mem_cons_of_mem _ (sub m)

/-- A result, cancellation or nonterminal completion leaves every loan
    pinned. Worker moves can change only the resumable grant. -/
theorem pinned {l p es d} (h : run l (start p) es = some d) : Pins l d :=
  (forward h (by simp [Pins,start])).2

private theorem visit {l c es d n v} (h : run l c es = some d)
    (ok : Pins l c) (done : d.rest = [.ret n v]) {xs} (live : xs ∈ scan c) :
    ∃ pre post m, es = pre ++ post ∧ run l c pre = some m ∧ xs = m.held := by
  induction es generalizing c with
  | nil =>
    cases h
    exact ⟨[],[],_,rfl,rfl,by simpa [scan,done,update] using live⟩
  | cons e es ih =>
    obtain ⟨m,a,b⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨st,pins⟩ := step a ok
    by_cases same : xs = c.held
    · exact ⟨[],_,c,rfl,rfl,same⟩
    have mem : xs ∈ scan m := by
      rcases st with eq | eq <;> simpa [eq,same] using live
    obtain ⟨pre,post,u,hpre,uok,res⟩ := ih b pins mem
    exact ⟨e::pre,post,u,by rw [hpre,List.cons_append],by rw [run,a];exact uok,res⟩

def Completes (p : Interface) : Prop :=
  ∃ es d n v, run (fun _ => []) (start p) es = some d ∧ d.rest = [.ret n v]

theorem completes {ps plan values i p result}
    (atRole : ps[i]? = some p)
    (witness : outcome ps plan values i = some result) : Completes p := by
  unfold outcome at witness
  simp only [bind,Option.bind_eq_some_iff,atRole,Option.some.injEq] at witness
  obtain ⟨_,_,_,rfl,c,h,tail⟩ := witness
  split at tail <;> try contradiction
  exact ⟨_,c,_,_,h,by assumption⟩

theorem reachable {rs : List Row} {p : Interface} (proj : rs.map Prod.fst = p.code)
    {l es d} (h : run l (start p) es = some d) :
    resident rs d.held ∈ cuts rs p.inputs := by
  rw [cuts,proj]
  exact List.mem_map_of_mem ((forward h (by simp [Pins,start])).1 (first d))

/-- One completing execution suffices for the converse. Soundness allows
    all loans, including histories that never reach the return. -/
theorem exact {rs : List Row} {p : Interface} (proj : rs.map Prod.fst = p.code)
    (done : Completes p) (live : List Nat) :
    live ∈ cuts rs p.inputs ↔
      ∃ l es d, run l (start p) es = some d ∧ live = resident rs d.held := by
  constructor
  · rw [cuts,proj]
    intro mem
    obtain ⟨xs,cut,rfl⟩ := List.mem_map.mp mem
    obtain ⟨es,d,n,v,path,last⟩ := done
    obtain ⟨_,_,_,_,exec,eq⟩ := visit path (by simp [Pins,start]) last cut
    exact ⟨_,_,_,exec,congrArg _ eq⟩
  · rintro ⟨_,_,_,exec,rfl⟩
    exact reachable proj exec

theorem optimal {rs : List Row} {p : Interface} {bank : Target.Layout}
    (proj : rs.map Prod.fst = p.code) (done : Completes p)
    (ok : valid rs bank p.inputs) (width : Nat) :
    (∀ l es d, run l (start p) es = some d → (resident rs d.held).length ≤ width) ↔
      bank.width ≤ width := by
  constructor
  · intro bound
    simp only [valid, Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at ok
    obtain ⟨live,cut,full⟩ := ok.2
    obtain ⟨l,es,d,exec,rfl⟩ := (exact proj done live).mp cut
    rw [← full]
    exact bound l es d exec
  · intro enough l es d exec
    simp only [valid, Bool.and_eq_true, List.all_eq_true] at ok
    exact Nat.le_trans (Target.Layout.fits_length (ok.1 _ (reachable proj exec))) enough


/-- Every completing history visits the maximum, even with a different
    schedule, worker, set of loans or sequence of input values. -/
theorem attained {rs : List Row} {p : Interface} {bank : Target.Layout}
    (proj : rs.map Prod.fst = p.code) (ok : valid rs bank p.inputs)
    {l es d n v} (path : run l (start p) es = some d) (last : d.rest = [.ret n v]) :
    ∃ pre post m, es = pre ++ post ∧ run l (start p) pre = some m ∧
      (resident rs m.held).length = bank.width := by
  simp only [valid,Bool.and_eq_true,List.any_eq_true,beq_iff_eq] at ok
  obtain ⟨live,cut,full⟩ := ok.2
  rw [cuts,proj] at cut
  obtain ⟨xs,mem,rfl⟩ := List.mem_map.mp cut
  obtain ⟨pre,post,m,eq,exec,rfl⟩ := visit path (by simp [Pins,start]) last mem
  exact ⟨pre,post,m,eq,exec,full⟩

theorem custody {rs : List Row} {p : Interface} {bank : Target.Layout}
    (proj : rs.map Prod.fst = p.code) (ok : valid rs bank p.inputs)
    {l es d} (path : run l (start p) es = some d) :
    Pins l d ∧ bank.fits (resident rs d.held) := by
  simp only [valid,Bool.and_eq_true,List.all_eq_true] at ok
  exact ⟨pinned path,ok.1 _ (reachable proj path)⟩

/-- No other live cell can occupy a location pinned by a request. -/
theorem reserved {rs : List Row} {p : Interface} {bank : Target.Layout}
    (proj : rs.map Prod.fst = p.code) (ok : valid rs bank p.inputs)
    {l es d q r} (path : run l (start p) es = some d)
    (live : q ∈ d.ledger.live) (uses : r ∈ l q) (cell : loan rs r = none) :
    bank.addr r.name < bank.width ∧ ∀ j ∈ resident rs d.held,
      bank.addr j = bank.addr r.name → j = r.name := by
  have held := pinned path q live r uses
  have inside : r.name ∈ resident rs d.held :=
    List.mem_filterMap.mpr ⟨r,held,by simp [cell]⟩
  obtain ⟨bound,pair⟩ := separate ok (reachable proj path)
  exact ⟨bound _ inside,fun _ mem =>
    List.Pairwise.forall_of_forall_of_flip (R := fun i j => bank.addr i = bank.addr j → i = j)
      (fun _ _ _ => rfl) (pair.imp fun ne eq => (ne eq).elim)
      (pair.imp fun ne eq => (ne eq.symm).elim) mem inside⟩

end Koto.Port.Native.Frames
