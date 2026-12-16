import Proof.PortGroups

/-! One old report can retire any class. Which changes are possible
    using only the old monitor, for arbitrary catalogs and histories? -/

namespace Koto.Port.Cut.Handoff.Receipts.SingleReport

def broad (n : Nat) : Layout :=
  ⟨n,[List.range n],[⟨List.range n,[[]]⟩]⟩

variable {n : Nat} {h : History} {u : Extension} {t : Table}

theorem checked (n : Nat) : (broad n).checked = true := by
  simp [Layout.checked,Layout.slots,broad,Layout.verify,Layout.region,Layout.splitOK,
    Layout.flatten,same,List.range_succ]

private theorem report (n : Nat) :
    (broad n).select (List.range n) = some ⟨List.range n,[[]]⟩ := by
  simp [Layout.select,broad,same,List.all_eq_true]

def refresh (n : Nat) (h : History) (i : Nat) : History :=
  h ++ [.retire (List.range n),.send i]

private theorem live_index (valid : h.all (broad n).admits = true)
    (ok : ((broad n).run h).ok = true) {i}
    (live : (((broad n).run h).read 0).bits i = true) : i < n := by
  have rep := Layout.represents (checked n) valid
  rw [rep.2 (rep.1.symm.trans ok) 0 (Layout.top (checked n)).1,(Layout.top (checked n)).2] at live
  simpa [group,broad] using (capacity h).supported _ i live

/-- With at least two outstanding replies, a broad retirement keeps the entire
    support. A new send of any possible class restores the old table. -/
theorem invisible (valid : h.all (broad n).admits = true) (ok : ((broad n).run h).ok = true)
    (large : 1 < (((broad n).run h).read 0).count)
    {i} (live : (((broad n).run h).read 0).bits i = true) :
    (refresh n h i).all (broad n).admits = true ∧
    (broad n).run (refresh n h i) = (broad n).run h := by
  let p := ((broad n).run h).read 0
  have bound := live_index valid ok live
  constructor
  · simp [refresh,valid,Layout.admits,report,show (broad n).size = n from rfl,bound]
  · have old : (broad n).run h = ⟨true,[p]⟩ := by
      refine (Layout.rebuild valid).trans ?_
      rw [ok]
      rfl
    have cell : (p.retire Cell.nil).issue i = p := by
      have many : 1 < p.count := large
      simp only [Cell.retire,Cell.nil,Nat.zero_add,many,ite_true]
      refine Cell.ext (by simp [Cell.issue]; omega) fun k => ?_
      by_cases eq : k = i
      · subst k
        simp [Cell.issue,union,single,show p.bits i = true from live]
      · simp [Cell.issue,union,single,eq]
    have e : (broad n).run (refresh n h i) =
        ((broad n).step ((broad n).step ((broad n).run h) (.retire (List.range n))) (.send i)) := by
      simp [refresh,Layout.run,List.foldl_append]
    rw [e,old]
    have issued : ((broad n).region 0).contains i = true := by
      simpa [show (broad n).region 0 = List.range n from rfl] using bound
    have good : 0 < p.count := Nat.lt_trans Nat.zero_lt_one large
    simp only [Layout.step,report,Layout.build,show (broad n).slots = [0] from rfl,
      List.map_cons,List.map_nil,issued,ite_true]
    change (⟨decide (0 < p.count),[(p.retire Cell.nil).issue i]⟩ : Table) = _
    rw [cell,decide_eq_true good]

/-- A missing cell is recoverable when its region contains all possible
    classes or none of them. -/
private theorem constant {x : Region}
    (allOrNone : ∀ i ∈ x, (t.read 0).bits i = true →
      ∀ j < n, (t.read 0).bits j = true → j ∈ x) :
    ((broad n).fetch t x).isSome = true := by
  unfold Layout.fetch
  split
  · rfl
  let y := x.filter (t.read 0).bits
  by_cases e : y = []
  · simp [Layout.recover,show x.filter (t.read 0).bits = [] from e]
  obtain ⟨i,m⟩ := List.exists_mem_of_ne_nil _ e
  obtain ⟨mx,bit⟩ := List.mem_filter.mp m
  have fit : ((broad n).region 0).all (fun j => !(t.read 0).bits j || y.contains j) = true := by
    refine List.all_eq_true.mpr fun j mj => ?_
    have lt : j < n := List.mem_range.mp mj
    cases b : (t.read 0).bits j
    · rfl
    · simp [y,b,allOrNone i mx bit j lt b]
  have settled : ((broad n).scan t y).high ≤ ((broad n).scan t y).low.count := by
    simp only [Layout.scan,show (broad n).slots = [0] from rfl,List.foldl_cons,List.foldl_nil,
      Bounds.includeRow,Bounds.start,Cell.nil,Cell.fits,Cell.accumulate,Cell.merge,group,fit]
    grind
  simp only [Layout.recover]
  split
  · rfl
  · rw [ite_eq_left (Or.inl settled)]; rfl

/-- A failed conversion exposes two possible classes separated by a new row. -/
private theorem split_row (check : u.checked (broad n) = true)
    (ok : t.ok = true) (refused : (u.restore (broad n) t).isSome = false) :
    ∃ r ∈ u.layout.slots, ∃ i j, (t.read 0).bits i = true ∧ (t.read 0).bits j = true ∧
      i ∈ u.layout.region r ∧ j ∉ u.layout.region r := by
  simp only [Extension.checked,Bool.and_eq_true,List.all_eq_true] at check
  apply Classical.byContradiction
  intro no
  have ready (r) (mr : r ∈ u.layout.slots) :
      ((broad n).collect t (u.pieces r)).isSome = true := by
    obtain ⟨split,same⟩ := check.2 r mr
    have one (x) (part : x ∈ u.pieces r) : ((broad n).fetch t x).isSome = true := by
      apply constant
      intro i member live j lt bit
      have range : ∀ a ∈ u.pieces r, ∀ k ∈ a, k < n := by
        clear same part
        generalize u.pieces r = xs at *
        induction xs with
        | nil => simp
        | cons a xs ih =>
          simp only [Layout.independent,Bool.and_eq_true] at split
          have head : ∀ k ∈ a, k < n := fun k m => of_decide_eq_true (List.all_eq_true.mp split.1.1.1 k m)
          have tail := ih split.2
          grind
      apply Classical.byContradiction
      intro outside
      have e := Layout.split_separates (r := ⟨List.range n,[[]]⟩) split part
        (by simp [broad]) (List.mem_range.mpr (range x part i member))
        (List.mem_range.mpr lt) member outside
      have eq := same_eq same
      have mem (k) : k ∈ (u.pieces r).flatten ↔ k ∈ u.layout.region r := by
        simpa [group] using Bool.eq_iff_iff.mp (congrFun eq k)
      exact no ⟨r,mr,i,j,live,bit,(mem i).mp e.1,fun m => e.2 ((mem j).mpr m)⟩
    clear same split
    generalize u.pieces r = xs at *
    induction xs with
    | nil => rfl
    | cons a xs ih =>
      obtain ⟨p,eq⟩ := Option.isSome_iff_exists.mp (one a (by simp))
      obtain ⟨q,f⟩ := Option.isSome_iff_exists.mp (ih (fun x m => one x (by simp [m])))
      simp [Layout.collect,eq,f]
  have yes : (u.restore (broad n) t).isSome = true := by
    simpa [Extension.restore,ok,List.all_eq_true] using ready
  rw [yes] at refused
  contradiction

/-- Every refusal has two witnesses of the same length. The witnesses
    share the entire prefix and the next receipt. Only the last send differs. -/
theorem witnesses (check : u.checked (broad n) = true)
    (valid : h.all (broad n).admits = true) (ok : ((broad n).run h).ok = true)
    (refused : (u.restore (broad n) ((broad n).run h)).isSome = false) :
    ∃ i j, (refresh n h i).all (broad n).admits = true ∧
      (refresh n h j).all (broad n).admits = true ∧
      (broad n).run (refresh n h i) = (broad n).run h ∧
      (broad n).run (refresh n h j) = (broad n).run h ∧
      u.layout.run (refresh n h i) ≠ u.layout.run (refresh n h j) := by
  have many : 1 < (((broad n).run h).read 0).count := by
    apply Nat.lt_of_not_ge
    intro small
    rw [Extension.last_reply check (checked n) ok small] at refused
    contradiction
  obtain ⟨r,m,i,j,a,b,hit,miss⟩ := split_row check ok refused
  obtain ⟨vi,ei⟩ := invisible valid ok many a
  obtain ⟨vj,ej⟩ := invisible valid ok many b
  refine ⟨i,j,vi,vj,ei,ej,?_⟩
  intro eq
  let base := u.layout.run (h ++ [.retire (List.range n)])
  have step (k) : u.layout.run (refresh n h k) = u.layout.step base (.send k) := by
    simp [refresh,base,Layout.run,List.foldl_append]
  rw [step i,step j] at eq
  have counts := congrArg (fun s : Table => (s.read r).count) eq
  simp only [Layout.step,Layout.read_build _ _ m] at counts
  simp [hit,miss,Cell.issue] at counts

/-- Exact recovery is possible precisely when the stored table fixes the
    new table on the entire class of admitted histories it represents. -/
theorem exact_iff (check : u.checked (broad n) = true)
    (valid : h.all (broad n).admits = true) (ok : ((broad n).run h).ok = true) :
    (u.restore (broad n) ((broad n).run h)).isSome = true ↔
    ∀ k, k.all (broad n).admits = true → (broad n).run k = (broad n).run h →
      u.layout.run k = u.layout.run h := by
  constructor
  · intro yes k vk eq
    obtain ⟨v,found⟩ := Option.isSome_iff_exists.mp yes
    have result := Extension.restore_exact check (checked n) valid found
    rw [← eq] at found
    exact (Extension.restore_exact check (checked n) vk found).symm.trans result
  · intro unique
    apply Classical.byContradiction
    intro bad
    obtain ⟨i,j,vi,vj,ei,ej,ne⟩ := witnesses check valid ok (by simpa using bad)
    exact ne ((unique _ vi ei).trans (unique _ vj ej).symm)

private theorem repeat_iff (h : History) (xs : Region) (q : Nat) :
    (capacity (h ++ List.replicate q (.retire xs))).ok = true ↔
    (capacity h).ok = true ∧ q ≤ (capacity h).atSet (group xs) := by
  induction q generalizing h with
  | zero => simp
  | succ q ih =>
    have id : union (group xs) (group xs) = group xs := by funext; simp [union]
    rw [List.replicate_succ,← List.singleton_append,← List.append_assoc,ih]
    simp only [next,Capacity.step,Capacity.take,Bool.and_eq_true,decide_eq_true_eq,id]
    grind

/-- A layout that remembers a distinction irrelevant to *every* report
    can need more information than future legality alone. This condition
    asks for a report witnessing each distinction between catalog entries. -/
def Observable (l : Layout) :=
  ∀ r ∈ l.slots, ∀ i < l.size, ∀ j < l.size, i ∈ l.region r → j ∉ l.region r →
    ∃ xs, l.admits (.retire xs) = true ∧ group xs i ≠ group xs j

private theorem probe (check : u.checked (broad n) = true)
    {i j} (vi : (refresh n h i).all (broad n).admits = true)
    (vj : (refresh n h j).all (broad n).admits = true)
    (oi : ((broad n).run (refresh n h i)).ok = true)
    (oj : ((broad n).run (refresh n h j)).ok = true)
    {xs} (admit : u.layout.admits (.retire xs) = true)
    (diff : group xs i ≠ group xs j) :
    ∃ q, (u.layout.run (refresh n h i ++ List.replicate q (.retire xs))).ok ≠
      (u.layout.run (refresh n h j ++ List.replicate q (.retire xs))).ok := by
  let base := capacity (h ++ [.retire (List.range n)])
  let q := base.atSet (group xs) + 1
  have count (a) : (capacity (refresh n h a)).atSet (group xs) =
      base.atSet (group xs) + if group xs a then 1 else 0 := by
    have eq : refresh n h a = (h ++ [.retire (List.range n)]) ++ [.send a] := by simp [refresh]
    rw [eq,next]
    rfl
  have known : (List.replicate q (TrafficEvent.retire xs)).all u.layout.admits = true := by
    apply List.all_eq_true.mpr
    intro e m
    have := (List.mem_replicate.mp m).2
    exact this.symm ▸ admit
  have decide (k : History) (v : k.all (broad n).admits = true)
      (ok : ((broad n).run k).ok = true) :
      (u.layout.run (k ++ List.replicate q (.retire xs))).ok = true ↔
        q ≤ (capacity k).atSet (group xs) := by
    have new := Extension.includes check v
    have nextOK : u.layout.checked = true := by
      simp only [Extension.checked,Bool.and_eq_true] at check
      exact check.1.1.1
    have good := (Layout.represents (checked n) v).1.symm.trans ok
    rw [(Layout.represents nextOK (show (k ++ List.replicate q (TrafficEvent.retire xs)).all
      u.layout.admits = true by simp [new,known])).1,repeat_iff,good]
    simp
  refine ⟨q,fun e => ?_⟩
  have a := decide _ vi oi
  have b := decide _ vj oj
  rw [e,count] at a
  rw [count] at b
  unfold q at a b
  grind

/-- For an observable layout even answering legality alone needs this
    test. One repeated report suffices to distinguish the two histories. -/
theorem legality_iff (check : u.checked (broad n) = true) (obs : Observable u.layout)
    (valid : h.all (broad n).admits = true) (ok : ((broad n).run h).ok = true) :
    (u.restore (broad n) ((broad n).run h)).isSome = true ↔
    ∀ k, k.all (broad n).admits = true → (broad n).run k = (broad n).run h →
      ∀ xs, u.layout.admits (.retire xs) = true → ∀ q,
        (u.layout.run (k ++ List.replicate q (.retire xs))).ok =
          (u.layout.run (h ++ List.replicate q (.retire xs))).ok := by
  constructor
  · intro yes k vk eq xs _ q
    have e := (exact_iff check valid ok).mp yes k vk eq
    simp only [Layout.run,List.foldl_append] at e ⊢
    rw [e]
  intro unique
  apply Classical.byContradiction
  intro bad
  have refused : (u.restore (broad n) ((broad n).run h)).isSome = false := by simpa using bad
  have many : 1 < (((broad n).run h).read 0).count := by
    apply Nat.lt_of_not_ge
    intro small
    exact bad (Extension.last_reply check (checked n) ok small)
  obtain ⟨r,m,i,j,a,b,hit,miss⟩ := split_row check ok refused
  obtain ⟨vi,ei⟩ := invisible valid ok many a
  obtain ⟨vj,ej⟩ := invisible valid ok many b
  have bound (k) (v : (refresh n h k).all (broad n).admits = true) : k < u.layout.size :=
    of_decide_eq_true (List.all_eq_true.mp (Extension.includes check v) (.send k)
      (by simp [refresh]))
  obtain ⟨xs,admit,diff⟩ := obs r m i (bound i vi) j (bound j vj) hit miss
  obtain ⟨q,ne⟩ := probe check vi vj (ei.symm ▸ ok) (ej.symm ▸ ok) admit diff
  exact ne ((unique _ vi ei xs admit q).trans (unique _ vj ej xs admit q).symm)

/-- With several outstanding occurrences, the new reports must
    treat all possible old classes alike. -/
theorem criterion (check : u.checked (broad n) = true) (obs : Observable u.layout)
    (valid : h.all (broad n).admits = true) (ok : ((broad n).run h).ok = true) :
    let p := ((broad n).run h).read 0
    (u.restore (broad n) ((broad n).run h)).isSome = true ↔
    p.count ≤ 1 ∨ ∀ i j, p.bits i = true → p.bits j = true →
      ∀ xs, u.layout.admits (.retire xs) = true → group xs i = group xs j := by
  dsimp only
  constructor
  · intro yes
    by_cases small : (((broad n).run h).read 0).count ≤ 1
    · exact Or.inl small
    right
    intro i j a b xs admit
    apply Classical.byContradiction
    intro diff
    obtain ⟨vi,ei⟩ := invisible valid ok (Nat.lt_of_not_ge small) a
    obtain ⟨vj,ej⟩ := invisible valid ok (Nat.lt_of_not_ge small) b
    obtain ⟨q,ne⟩ := probe check vi vj (ei.symm ▸ ok) (ej.symm ▸ ok) admit diff
    have unique := (legality_iff check obs valid ok).mp yes
    exact ne ((unique _ vi ei xs admit q).trans (unique _ vj ej xs admit q).symm)
  · rintro (small|same)
    · exact Extension.last_reply check (checked n) ok small
    apply Classical.byContradiction
    intro bad
    obtain ⟨r,m,i,j,a,b,hit,miss⟩ := split_row check ok (by simpa using bad)
    have size : u.layout.size = n := by
      simp only [Extension.checked,Bool.and_eq_true,decide_eq_true_eq] at check
      exact check.1.1.2
    obtain ⟨xs,admit,ne⟩ := obs r m i (size.symm ▸ live_index valid ok a)
      j (size.symm ▸ live_index valid ok b) hit miss
    exact ne (same i j a b xs admit)

/-- A finite check uses the actual position of each class in the masks. -/
def visible (l : Layout) : Bool :=
  l.slots.all fun r => (List.range l.size).all fun i => (List.range l.size).all fun j =>
    !(l.region r).contains i || (l.region r).contains j ||
      l.rules.any fun a => l.admits (.retire a.mask) && a.mask.contains i != a.mask.contains j

theorem observable_of_visible (l : Layout) (vis : visible l = true) : Observable l := by
  intro r mr i mi j mj one two
  have h := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp vis r mr)
    i (List.mem_range.mpr mi)) j (List.mem_range.mpr mj)
  simp [one,two,List.any_eq_true] at h
  obtain ⟨a,_,admits,ne⟩ := h
  exact ⟨a.mask,admits,by simpa [group] using ne⟩

/-- The host used to report only a delivery. Now it can name either team. -/
def teams : Extension :=
  ⟨⟨4,[[0,1,2,3],[2,3],[0,1]],
     [⟨[0,1,2,3],[[],[],[]]⟩,⟨[0,1],[[1],[1],[]]⟩,⟨[2,3],[[2],[],[2]]⟩]⟩,
   [[[0,1,2,3]],[[2,3]],[[0,1]]]⟩

theorem checkedTeams : teams.checked (broad 4) = true ∧ Observable teams.layout :=
  ⟨by decide +kernel,observable_of_visible _ (by decide +kernel)⟩

theorem examples :
    (teams.restore (broad 4) ((broad 4).run [.send 0,.send 1])).isSome = true ∧
    (teams.restore (broad 4) ((broad 4).run [.send 0,.send 2])).isSome = false ∧
    (teams.restore (broad 4) ((broad 4).run
      [.send 0,.send 2,.retire [0,1,2,3]])).isSome = true := by decide +kernel

#print axioms witnesses
#print axioms exact_iff
#print axioms legality_iff
#print axioms criterion
#print axioms checkedTeams
#print axioms examples
end Koto.Port.Cut.Handoff.Receipts.SingleReport
