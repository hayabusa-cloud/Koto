import Proof.AdmissionProtocol

/-! A native issuer tests permissions already delivered for one immutable
request. An owner who sees only issued permissions must allow any delivery
subset. Components within one call share a single delivery state. -/
namespace Koto.Issuer

inductive Sink where
  | refuse | separate | borrow
  deriving DecidableEq, Repr

inductive Code where
  | ret (out : Sink)
  | test (site : Nat) (yes no : Code)
  deriving DecidableEq, Repr

abbrev Grants := Nat → Bool
def Below (a b : Grants) := ∀ i, a i = true → b i = true
def Holds (g : Grants) (xs : List Nat) := ∀ i ∈ xs, g i = true

def Code.eval (g : Grants) : Code → Sink
  | .ret out => out
  | .test i yes no => if g i then yes.eval g else no.eval g

/-- A local Boolean binding has two exits. Its caller supplies their meanings. -/
inductive Guard where
  | ret (value : Bool)
  | test (site : Nat) (yes no : Guard)

def Guard.eval (d : Grants) : Guard → Bool
  | .ret b => b
  | .test i y n => if d i then y.eval d else n.eval d

def Guard.expand (k : Bool → Code) : Guard → Code
  | .ret b => k b
  | .test i y n => .test i (y.expand k) (n.expand k)

private def Code.after (i : Nat) (b : Bool) : Code → Code
  | .ret r => .ret r
  | .test j y n =>
    if i = j then (if b then y else n) else .test j (y.after i b) (n.after i b)

/-- Specialize both continuations on the answer just obtained. -/
def Guard.bind (k : Bool → Code) : Guard → Code
  | .ret b => k b
  | .test i y n =>
    .test i (y.bind fun b => (k b).after i true) (n.bind fun b => (k b).after i false)

private theorem after_eval (c : Code) (i : Nat) (d : Grants) :
    (c.after i (d i)).eval d = c.eval d := by
  induction c with
  | ret => rfl
  | test j y n ih jh =>
    by_cases h : i = j
    · subst j
      cases e : d i <;> simp [Code.after, Code.eval, e]
    · simp [Code.after, h, Code.eval, ih, jh]

theorem Guard.bind_eval (g : Guard) (k : Bool → Code) (d : Grants) :
    (g.bind k).eval d = (k (g.eval d)).eval d := by
  induction g generalizing k with
  | ret => rfl
  | test i y n ih jh =>
    cases h : d i <;> simp [bind, Code.eval, h, eval, ih, jh] <;>
      exact h ▸ after_eval _ i d

structure Path where
  present : List Nat := []
  absent : List Nat := []
  deriving DecidableEq, Repr

def Path.accepts (p : Path) (g : Grants) :=
  Holds g p.present ∧ ∀ i ∈ p.absent, g i = false

def Path.consistent (p : Path) : Bool := p.present.all fun i => !p.absent.contains i

def Code.paths (out : Sink) : Code → List Path
  | .ret r => if r = out then [{}] else []
  | .test i yes no =>
    ((yes.paths out).map fun p => { p with present := i :: p.present }) ++
    ((no.paths out).map fun p => { p with absent := i :: p.absent })

theorem path_exact (c : Code) (g : Grants) (out : Sink) :
    c.eval g = out ↔ ∃ p ∈ c.paths out, p.accepts g := by
  induction c with
  | ret r => by_cases h : r = out <;> simp [Code.eval,Code.paths,h,Path.accepts,Holds]
  | test i yes no ih jh =>
    constructor
    · intro run
      cases h : g i
      · obtain ⟨p,hp,acc⟩ := jh.mp (by simpa [Code.eval,h] using run)
        refine ⟨{p with absent := i :: p.absent},List.mem_append_right _ (List.mem_map_of_mem hp),acc.1,?_⟩
        intro j hj
        rcases List.mem_cons.mp hj with rfl | mem
        · exact h
        · exact acc.2 _ mem
      · obtain ⟨p,hp,acc⟩ := ih.mp (by simpa [Code.eval,h] using run)
        refine ⟨{p with present := i :: p.present},List.mem_append_left _ (List.mem_map_of_mem hp),?_,acc.2⟩
        intro j hj
        rcases List.mem_cons.mp hj with rfl | mem
        · exact h
        · exact acc.1 _ mem
    · rintro ⟨p,mem,acc⟩
      rcases List.mem_append.mp mem with left | right
      · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp left
        simpa [Code.eval,acc.1 _ List.mem_cons_self] using
          ih.mpr ⟨p,hp,fun _ h => acc.1 _ (List.mem_cons_of_mem _ h),acc.2⟩
      · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp right
        simpa [Code.eval,acc.2 _ List.mem_cons_self] using
          jh.mpr ⟨p,hp,acc.1,fun _ h => acc.2 _ (List.mem_cons_of_mem _ h)⟩

theorem interval (c : Code) (out : Sink) (lo hi : Grants) :
    (∃ d, Below lo d ∧ Below d hi ∧ c.eval d = out) ↔
      Below lo hi ∧ ∃ p ∈ c.paths out, p.consistent = true ∧ Holds hi p.present ∧
        ∀ i ∈ p.absent, lo i = false := by
  constructor
  · rintro ⟨d,lower,upper,run⟩
    obtain ⟨p,mem,yes,no⟩ := (path_exact ..).mp run
    refine ⟨fun i h => upper i (lower i h), p, mem, ?_, fun i h => upper i (yes i h), ?_⟩
    · apply List.all_eq_true.mpr
      intro i hp
      have conflict : i ∉ p.absent := fun hn => Bool.noConfusion ((yes i hp).symm.trans (no i hn))
      simp [conflict]
    · intro i hn
      cases h : lo i
      · rfl
      · exact False.elim (Bool.noConfusion ((lower i h).symm.trans (no i hn)))
  · rintro ⟨bounds,p,mem,ok,yes,no⟩
    let d : Grants := fun i => lo i || p.present.contains i
    refine ⟨d, fun i h => by simp [d,h], ?_, (path_exact ..).mpr ⟨p,mem,?_,?_⟩⟩
    · intro i h
      rcases (Bool.or_eq_true_iff.mp h) with left | right
      · exact bounds i left
      · exact yes i (List.contains_iff_mem.mp right)
    · intro i h; simp [d,h]
    · intro i h
      have conflict : i ∉ p.present := by
        intro hp
        have := (List.all_eq_true.mp ok) i hp
        simp [h] at this
      simp [d,no i h,conflict]

-- The prefix stores the most recent answer first. Restore source order
-- when joining it to a suffix from the declarative path enumeration.
private def Path.attach (pre tail : Path) : Path :=
  ⟨pre.present.reverse ++ tail.present, pre.absent.reverse ++ tail.absent⟩

private def Code.walk (out : Sink) (pre : Path) : Code → List Path
  | .ret r => if r = out then [pre.attach {}] else []
  | .test i yes no =>
    (if pre.absent.contains i then [] else yes.walk out {pre with present := i :: pre.present}) ++
    (if pre.present.contains i then [] else no.walk out {pre with absent := i :: pre.absent})

-- A contradictory prefix has no consistent extension. Otherwise each child
-- inherits the answer just chosen, including answers on a negative branch.
private theorem walk_eq (c : Code) (out : Sink) (pre : Path) :
    (if pre.consistent then c.walk out pre else []) =
      ((c.paths out).map pre.attach).filter Path.consistent := by
  induction c generalizing pre with
  | ret r =>
    have h : (pre.attach {}).consistent = true ↔ pre.consistent = true := by
      simp [Path.attach, Path.consistent, List.all_eq_true]
    by_cases e : r = out <;> simp [Code.walk, Code.paths, h, e, List.filter_cons]
  | test i yes no ih jh =>
    have pos : {pre with present := i :: pre.present}.consistent = true ↔
        pre.consistent = true ∧ i ∉ pre.absent := by
      simp [Path.consistent, and_comm]
    have neg : {pre with absent := i :: pre.absent}.consistent = true ↔
        pre.consistent = true ∧ i ∉ pre.present := by
      simp [Path.consistent, List.all_eq_true, forall_and, List.forall_mem_ne', and_comm]
    simp only [Code.paths, List.map_append, List.filter_append, List.map_map]
    have hy : (pre.attach ∘ fun p => {p with present := i :: p.present}) =
        {pre with present := i :: pre.present}.attach := by
      funext p
      simp [Path.attach]
    have hn : (pre.attach ∘ fun p => {p with absent := i :: p.absent}) =
        {pre with absent := i :: pre.absent}.attach := by
      funext p
      simp [Path.attach]
    rw [hy, hn, ← ih, ← jh]
    simp only [Code.walk, pos, neg, List.contains_iff_mem]
    by_cases h : pre.consistent <;> simp [h]

def Code.supports (out : Sink) (c : Code) : List (List Nat) :=
  (c.walk out {}).map fun p => p.present.eraseDups

/-- Pruning inconsistent prefixes preserves order and duplicates before minimization. -/
theorem supports_eq (c : Code) (out : Sink) :
    c.supports out = ((c.paths out).filter Path.consistent).map (fun p => p.present.eraseDups) := by
  have h := walk_eq c out {}
  have empty : Path.attach {} = id := by funext p; simp [Path.attach]
  simp [empty, Path.consistent] at h
  simp [Code.supports, h]

-- The order of first positive reads and the set of negative answers
-- determine the remaining routes, even when raw paths differ.
private def Code.report (out : Sink) (p : Path) (c : Code) :=
  (c.walk out p).map fun r => r.present.eraseDups

private theorem report_congr (c : Code) (out : Sink) (p q : Path)
    (pos : p.present.reverse.eraseDups = q.present.reverse.eraseDups)
    (neg : ∀ i, i ∈ p.absent ↔ i ∈ q.absent) :
    c.report out p = c.report out q := by
  induction c generalizing p q with
  | ret r => by_cases h : r = out <;> simp [Code.report, Code.walk, Path.attach, pos, h]
  | test i y n ih jh =>
    have hp : i ∈ p.present ↔ i ∈ q.present := by
      simpa [List.mem_eraseDups] using (show i ∈ p.present.reverse.eraseDups ↔
        i ∈ q.present.reverse.eraseDups by rw [pos])
    have h := ih {p with present := i :: p.present} {q with present := i :: q.present}
      (by simp [List.eraseDups_append, List.cons_removeAll, pos, hp]) neg
    have j := jh {p with absent := i :: p.absent} {q with absent := i :: q.absent}
      pos (by simp [neg])
    simp only [Code.report, Code.walk, List.map_append, List.contains_iff_mem, neg, hp] at h j ⊢
    split <;> split <;> simp only [h, j]

private theorem report_after (c : Code) (out : Sink) (p : Path) (i : Nat) (b : Bool)
    (pos : i ∈ p.present ↔ b = true) (neg : i ∈ p.absent ↔ b = false) :
    (c.after i b).report out p = c.report out p := by
  induction c generalizing p with
  | ret => rfl
  | test j y n ih jh =>
    by_cases h : i = j
    · subst j
      cases b
      · have eq := report_congr n out p {p with absent := i :: p.absent} rfl
          (by
            intro j
            by_cases h : j = i <;> simp [h, neg])
        simpa [Code.report, Code.after, Code.walk, pos, neg] using eq
      · have eq := report_congr y out p {p with present := i :: p.present}
          (by simp [List.eraseDups_append, List.cons_removeAll, pos]) (by simp)
        simpa [Code.report, Code.after, Code.walk, pos, neg] using eq
    · have hy := ih {p with present := j :: p.present} (by simp [h, pos]) neg
      have hn := jh {p with absent := j :: p.absent} pos (by simp [h, neg])
      simp only [Code.report, Code.after, ite_eq_right h, Code.walk, List.map_append] at hy hn ⊢
      split <;> split <;> simp only [hy, hn]

-- A continuation can be specialized as soon as it agrees on every
-- consistent extension of the current prefix.
private theorem bind_report (g : Guard) (k l : Bool → Code) (out : Sink) (p : Path)
    (agree : ∀ b q, p.present ⊆ q.present → p.absent ⊆ q.absent → q.consistent →
      (k b).report out q = (l b).report out q) :
    p.consistent → (g.bind k).report out p = (g.expand l).report out p := by
  induction g generalizing k p with
  | ret b => exact agree b p (by simp) (by simp)
  | test i y n ih jh =>
    have hy := ih (fun b => (k b).after i true) {p with present := i :: p.present} (by
      intro b q ps ns ok
      obtain ⟨mem, sub⟩ := List.cons_subset.mp ps
      have hn : i ∉ q.absent := by simpa using (List.all_eq_true.mp ok i mem)
      rw [report_after _ _ _ _ _ (by simp [mem]) (by simp [hn]), agree b q sub ns ok])
    have hn := jh (fun b => (k b).after i false) {p with absent := i :: p.absent} (by
      intro b q ps ns ok
      obtain ⟨mem, sub⟩ := List.cons_subset.mp ns
      have hp : i ∉ q.present := by
        intro has
        have := List.all_eq_true.mp ok i has
        simp [mem] at this
      rw [report_after _ _ _ _ _ (by simp [hp]) (by simp [mem]), agree b q ps sub ok])
    intro ok
    replace hy := fun h : i ∉ p.absent => hy (by simp [Path.consistent, h] at ok ⊢; exact ok)
    replace hn := fun h : i ∉ p.present => hn (by
      simp [Path.consistent, List.all_eq_true] at ok ⊢
      intro j hj
      exact ⟨by rintro rfl; contradiction, ok j hj⟩)
    simp only [Guard.bind, Guard.expand, Code.report, Code.walk, List.map_append,
      List.contains_iff_mem] at hy hn ⊢
    congr 1
    · split
      · rfl
      · exact hy (by assumption)
    · split
      · rfl
      · exact hn (by assumption)

/-- Specialization also preserves the order of release obstacles. -/
theorem Guard.bind_supports (g : Guard) (k : Bool → Code) (out : Sink) :
    (g.bind k).supports out = (g.expand k).supports out :=
  bind_report g k k out {} (by intros; rfl) rfl

def Permitted (rs : List (List Nat)) (g : Grants) := ∃ r ∈ rs, Holds g r
def May (c : Code) (out : Sink) (issued : Grants) :=
  ∃ delivered, Below delivered issued ∧ c.eval delivered = out

theorem supports_exact (c : Code) (out : Sink) (g : Grants) :
    Permitted (c.supports out) g ↔ May c out g := by
  rw [supports_eq]
  have eq := (interval c out (fun _ => false) g).symm
  simp [Below] at eq
  change _ ↔ ∃ d, (∀ i, d i = true → g i = true) ∧ c.eval d = out
  rw [← eq]
  constructor
  · rintro ⟨r,m,ok⟩
    obtain ⟨p,hit,rfl⟩ := List.mem_map.mp m
    exact ⟨p,(List.mem_filter.mp hit).1,(List.mem_filter.mp hit).2,fun i h => ok i (List.mem_eraseDups.mpr h)⟩
  · rintro ⟨p,mem,ok,yes⟩
    exact ⟨_,List.mem_map_of_mem (List.mem_filter.mpr ⟨mem,ok⟩),fun i h => yes i (List.mem_eraseDups.mp h)⟩

def insert (r : List Nat) (rs : List (List Nat)) : List (List Nat) :=
  if rs.any (fun s => decide (s ⊆ r)) then rs else r :: rs.filter (fun s => !decide (r ⊆ s))

def minimal (rs : List (List Nat)) := rs.foldr insert []

private theorem insert_exact (r : List Nat) (rs : List (List Nat)) (g : Grants) :
    Permitted (insert r rs) g ↔ Holds g r ∨ Permitted rs g := by
  unfold insert
  split
  · rename_i hit
    obtain ⟨s,mem,h⟩ := List.any_eq_true.mp hit
    exact ⟨Or.inr, fun | .inl yes => ⟨s,mem,fun i hi => yes i (of_decide_eq_true h hi)⟩
                        | .inr yes => yes⟩
  · constructor
    · rintro ⟨s,mem,yes⟩
      rcases List.mem_cons.mp mem with eq | kept
      · exact .inl (eq ▸ yes)
      · exact .inr ⟨s,(List.mem_filter.mp kept).1,yes⟩
    · rintro (yes | ⟨s,mem,yes⟩)
      · exact ⟨r,List.mem_cons_self,yes⟩
      · by_cases h : r ⊆ s
        · exact ⟨r,List.mem_cons_self,fun i hi => yes i (h hi)⟩
        · exact ⟨s,List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨mem,by simp [h]⟩),yes⟩

theorem minimal_exact (rs : List (List Nat)) (g : Grants) :
    Permitted (minimal rs) g ↔ Permitted rs g := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    change Permitted (insert r (minimal rs)) g ↔ _
    rw [insert_exact,ih]
    simp [Permitted]

def Independent (rs : List (List Nat)) := rs.Pairwise (fun a b => ¬a ⊆ b ∧ ¬b ⊆ a)

theorem minimal_independent (rs : List (List Nat)) : Independent (minimal rs) := by
  induction rs with
  | nil => exact .nil
  | cons r rs ih =>
    change Independent (insert r (minimal rs))
    unfold insert
    split
    · exact ih
    · rename_i miss
      apply List.pairwise_cons.mpr
      refine ⟨?_, ih.filter _⟩
      intro s kept
      obtain ⟨mem,negative⟩ := List.mem_filter.mp kept
      refine ⟨by simpa using negative, fun sub => miss (List.any_eq_true.mpr ⟨s,mem,by simp [sub]⟩)⟩

def Code.basis (out : Sink) (c : Code) := minimal (c.supports out)

theorem basis_exact (c : Code) (out : Sink) (g : Grants) :
    Permitted (c.basis out) g ↔ May c out g := (minimal_exact ..).trans (supports_exact ..)

private theorem apart {a : List (List Nat)} (ind : Independent a) {r t : List Nat}
    (rmem : r ∈ a) (tmem : t ∈ a) (ne : r ≠ t) : ¬t ⊆ r := by
  induction a with
  | nil => simp at rmem
  | cons x xs ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp ind
    rcases List.mem_cons.mp rmem with rfl | hr
    · rcases List.mem_cons.mp tmem with rfl | ht
      · exact False.elim (ne rfl)
      · exact (head _ ht).2
    · rcases List.mem_cons.mp tmem with rfl | ht
      · exact (head _ hr).1
      · exact ih tail hr ht

/-- Every row of an independent family occurs up to set equality in any
family with the same meaning. Apply in both directions for two bases. -/
theorem basis_unique {a b : List (List Nat)} (ind : Independent a)
    (same : ∀ g, Permitted a g ↔ Permitted b g) {r : List Nat} (mem : r ∈ a) :
    ∃ s ∈ b, s ⊆ r ∧ r ⊆ s := by
  have holds (xs : List Nat) : Holds (fun i => xs.contains i) xs := fun i h => by simp [h]
  obtain ⟨s,ms,hs⟩ := (same _).mp ⟨r,mem,holds r⟩
  obtain ⟨t,mt,ht⟩ := (same _).mpr ⟨s,ms,holds s⟩
  have sr : s ⊆ r := fun i h => List.contains_iff_mem.mp (hs i h)
  have ts : t ⊆ s := fun i h => List.contains_iff_mem.mp (ht i h)
  by_cases eq : r = t
  · exact ⟨s,ms,sr,eq ▸ ts⟩
  · exact False.elim (apart ind mem mt eq (fun i h => sr (ts h)))

def routes (tag : Nat) (c : Code) : List LoanAuthority.Route :=
  (c.basis .borrow).map fun sites => ⟨tag,sites⟩

theorem eligible_exact (c : Code) {kind : LoanAuthority.Kind} {q : Lifetime.Key} {tag : Nat}
    (typed : kind q = some tag) (gates : Nat → LoanAuthority.Gate) :
    LoanAuthority.eligible (routes tag c) kind gates q = true ↔
      May c .borrow (fun i => decide (q ∈ (gates i).pins)) := by
  rw [← basis_exact]
  simp only [LoanAuthority.eligible,typed,List.any_eq_true]
  constructor
  · rintro ⟨r,mem,ok⟩
    obtain ⟨sites,member,rfl⟩ := List.mem_map.mp mem
    exact ⟨sites,member,List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2⟩
  · rintro ⟨sites,mem,held⟩
    exact ⟨⟨tag,sites⟩,List.mem_map_of_mem mem,Bool.and_eq_true_iff.mpr ⟨Nat.beq_refl _,List.all_eq_true.mpr held⟩⟩

def inventory (entries : List (Nat × Code)) := entries.flatMap fun e => routes e.1 e.2

def covers (a b : List LoanAuthority.Route) : Bool :=
  b.all fun r => a.any fun s => s.kind == r.kind && decide (s.sites ⊆ r.sites)

def accepts (rs : List LoanAuthority.Route) (t : Nat) (g : Grants) :=
  ∃ r ∈ rs, r.kind = t ∧ Holds g r.sites

theorem covers_exact (a b : List LoanAuthority.Route) :
    covers a b = true ↔ ∀ t g, accepts b t g → accepts a t g := by
  simp only [covers,List.all_eq_true,List.any_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq]
  constructor
  · rintro incl t g ⟨r,mem,tag,holds⟩
    obtain ⟨s,ms,eq,sub⟩ := incl r mem
    exact ⟨s,ms,eq.trans tag,fun i hi => holds i (sub hi)⟩
  · intro incl r mem
    let g : Grants := fun i => r.sites.contains i
    obtain ⟨s,ms,eq,holds⟩ := incl r.kind g ⟨r,mem,rfl,fun i h => by simp [g,h]⟩
    exact ⟨s,ms,eq,fun i h => List.contains_iff_mem.mp (holds i h)⟩

theorem inventory_exact (entries : List (Nat × Code)) {kind : LoanAuthority.Kind} {q : Lifetime.Key}
    {tag : Nat} (typed : kind q = some tag) (gates : Nat → LoanAuthority.Gate) :
    LoanAuthority.eligible (inventory entries) kind gates q = true ↔
      ∃ c, (tag,c) ∈ entries ∧ May c .borrow (fun i => decide (q ∈ (gates i).pins)) := by
  simp only [inventory,LoanAuthority.eligible,typed,List.any_eq_true,List.mem_flatMap]
  constructor
  · rintro ⟨r,⟨⟨t,c⟩,entry,mem⟩,ok⟩
    obtain ⟨sites,hs,rfl⟩ := List.mem_map.mp mem
    obtain ⟨rfl,held⟩ := Bool.and_eq_true_iff.mp ok |>.imp Nat.eq_of_beq_eq_true id
    exact ⟨c,entry,(basis_exact ..).mp ⟨_,hs,List.all_eq_true.mp held⟩⟩
  · rintro ⟨c,entry,may⟩
    obtain ⟨sites,mem,held⟩ := (basis_exact ..).mpr may
    exact ⟨⟨tag,sites⟩,⟨(tag,c),entry,List.mem_map_of_mem mem⟩,
      Bool.and_eq_true_iff.mpr ⟨Nat.beq_refl _,List.all_eq_true.mpr held⟩⟩

def Code.sites : Code → List Nat
  | .ret _ => []
  | .test i a b => i :: (a.sites ++ b.sites)

/-- Every path reads fresh sites, extending the prefix independently on each branch. -/
def Code.ReadOnce (seen : Nat → Prop) : Code → Prop
  | .ret _ => True
  | .test i y n =>
    ¬seen i ∧ y.ReadOnce (fun j => j = i ∨ seen j) ∧ n.ReadOnce (fun j => j = i ∨ seen j)

def Guard.ReadOnce (seen : Nat → Prop) : Guard → Prop
  | .ret _ => True
  | .test i y n =>
    ¬seen i ∧ y.ReadOnce (fun j => j = i ∨ seen j) ∧ n.ReadOnce (fun j => j = i ∨ seen j)

private theorem after_readOnce (c : Code) (i : Nat) (b : Bool) {seen : Nat → Prop}
    (h : c.ReadOnce seen) : (c.after i b).ReadOnce (fun j => j = i ∨ seen j) := by
  induction c generalizing seen with
  | ret => trivial
  | test j y n ih jh =>
    obtain ⟨fresh, hy, hn⟩ := h
    by_cases e : i = j
    · subst j
      cases b <;> simp [Code.after, hy, hn]
    · have swap : (fun a => a = j ∨ a = i ∨ seen a) = (fun a => a = i ∨ a = j ∨ seen a) :=
        funext fun _ => propext or_left_comm
      simp only [Code.after, ite_eq_right e, Code.ReadOnce, swap]
      exact ⟨fun h => h.elim (Ne.symm e) fresh, ih hy, jh hn⟩

theorem Guard.bind_readOnce (g : Guard) (k : Bool → Code) {seen : Nat → Prop}
    (hg : g.ReadOnce seen) (hk : ∀ b, (k b).ReadOnce seen) :
    (g.bind k).ReadOnce seen := by
  induction g generalizing k seen with
  | ret b => exact hk b
  | test i y n ih jh =>
    obtain ⟨fresh, hy, hn⟩ := hg
    exact ⟨fresh, ih _ hy (fun b => after_readOnce _ i true (hk b)),
      jh _ hn (fun b => after_readOnce _ i false (hk b))⟩

private theorem path_fresh (c : Code) {seen : Nat → Prop} (h : c.ReadOnce seen) (out : Sink) :
    ∀ p ∈ c.paths out, p.consistent ∧ p.present.eraseDups = p.present ∧
      (∀ i ∈ p.present, ¬seen i) ∧ (∀ i ∈ p.absent, ¬seen i) := by
  induction c generalizing seen with
  | ret r => by_cases e : r = out <;> simp [Code.paths, Path.consistent, e]
  | test i y n ih jh =>
    obtain ⟨fresh, hy, hn⟩ := h
    intro p hp
    rcases List.mem_append.mp hp with pos | neg
    · obtain ⟨q, mem, rfl⟩ := List.mem_map.mp pos
      obtain ⟨ok, dedup, ps, ns⟩ := ih hy q mem
      have absent : i ∉ q.absent := fun m => ns i m (.inl rfl)
      have keep : (q.present.filter fun j => !j == i) = q.present :=
        List.filter_eq_self.mpr fun j m => by simp [show j ≠ i from fun e => ps j m (.inl e)]
      simp [Path.consistent, List.all_eq_true] at ok
      simp [Path.consistent, List.all_eq_true, absent, List.eraseDups_cons, keep, dedup, fresh]
      exact ⟨ok, fun j m h => ps j m (.inr h), fun j m h => ns j m (.inr h)⟩
    · obtain ⟨q, mem, rfl⟩ := List.mem_map.mp neg
      obtain ⟨ok, dedup, ps, ns⟩ := jh hn q mem
      simp [Path.consistent, List.all_eq_true] at ok
      simp [Path.consistent, List.all_eq_true, dedup, fresh]
      exact ⟨fun j m => ⟨fun e => ps j m (.inl e), ok j m⟩,
        fun j m h => ps j m (.inr h), fun j m h => ns j m (.inr h)⟩

/-- Route extraction can visit both children without a second grant environment. -/
theorem Code.supports_readOnce (c : Code) {seen : Nat → Prop} (h : c.ReadOnce seen) (out : Sink) :
    c.supports out = (c.paths out).map Path.present := by
  rw [supports_eq, List.filter_eq_self.mpr (fun p m => (path_fresh c h out p m).1)]
  exact List.map_congr_left fun p m => (path_fresh c h out p m).2.1

/-- A shared test records the read for replay and names its successor once. -/
inductive SharedCode where
  | ret (out : Sink)
  | test (site : Nat) (yes no : SharedCode)
  | shared (site : Nat) (next : SharedCode)

namespace SharedCode

def expand : SharedCode → Code
  | .ret r => .ret r
  | .test i y n => .test i y.expand n.expand
  | .shared i k => .test i k.expand k.expand

-- The children can agree after removing tests that only one of them reads.
private def join (i : Nat) (y n : Code) : Code :=
  if y = n then n else .test i y n

private theorem eval_join (i : Nat) (y n : Code) (d : Grants) :
    (join i y n).eval d = if d i then y.eval d else n.eval d := by
  unfold join
  split <;> simp_all [Code.eval]

def compact : SharedCode → Code
  | .ret r => .ret r
  | .test i y n => join i y.compact n.compact
  | .shared _ k => k.compact

theorem eval_compact (s : SharedCode) (d : Grants) :
    s.compact.eval d = s.expand.eval d := by
  induction s <;> simp_all [compact, expand, Code.eval, eval_join]

-- A suffix may follow many different lists of earlier tests. Compute
-- which sites it reads independently of the path used to reach it.
-- Each bit names one of the issuer's densely numbered sites.
private def sites : SharedCode → Nat
  | .ret _ => 0
  | .test i y n => 2^i ||| y.sites ||| n.sites
  | .shared i k => 2^i ||| k.sites

private def noRepeats : SharedCode → Bool
  | .ret _ => true
  | .test i y n => !y.sites.testBit i && !n.sites.testBit i && y.noRepeats && n.noRepeats
  | .shared i k => !k.sites.testBit i && k.noRepeats

def fresh (seen : List Nat) (s : SharedCode) : Bool :=
  s.noRepeats && seen.all fun i => !s.sites.testBit i

private theorem readOnce_iff (s : SharedCode) (seen : Nat → Prop) :
    s.expand.ReadOnce seen ↔ s.noRepeats = true ∧ ∀ j, seen j → s.sites.testBit j = false := by
  have absent (i : Nat) : (∀ j, seen j → ¬i = j) ↔ ¬seen i :=
    ⟨fun h a => h i a rfl, fun h _ a e => h (e.symm ▸ a)⟩
  induction s generalizing seen with
  | ret => simp [expand, Code.ReadOnce, noRepeats, sites]
  | test i y n ih jh =>
    simp [expand, Code.ReadOnce, noRepeats, sites, ih, jh, Nat.testBit_or, Nat.testBit_two_pow,
      or_imp, forall_and, absent, and_assoc, and_left_comm, and_comm]
  | shared i k ih =>
    simp [expand, Code.ReadOnce, noRepeats, sites, ih, Nat.testBit_or, Nat.testBit_two_pow,
      or_imp, forall_and, absent, and_assoc, and_left_comm, and_comm]

theorem fresh_iff (s : SharedCode) (seen : List Nat) :
    s.fresh seen = true ↔ s.expand.ReadOnce (fun i => i ∈ seen) := by
  simp [fresh, readOnce_iff, List.all_eq_true]

theorem fresh_expand (s : SharedCode) (seen : List Nat) (h : s.fresh seen = true) :
    s.expand.ReadOnce (fun i => i ∈ seen) := (s.fresh_iff seen).mp h

private theorem readOnce (s : SharedCode) {seen kept : Nat → Prop}
    (h : s.expand.ReadOnce seen) (sub : ∀ i, kept i → seen i) : s.compact.ReadOnce kept := by
  induction s generalizing seen kept with
  | ret => trivial
  | test i y n ih jh =>
    obtain ⟨fresh, hy, hn⟩ := h
    rw [compact, join]
    split
    · exact jh hn fun j hj => .inr (sub j hj)
    exact ⟨fun hi => fresh (sub i hi), ih hy (fun j => Or.imp_right (sub j)),
      jh hn (fun j => Or.imp_right (sub j))⟩
  | shared i k ih =>
    obtain ⟨_, hk, _⟩ := h
    exact ih hk (fun j hj => .inr (sub j hj))

-- Every route inserted into an arbitrary suffix remains covered,
-- even when a smaller route replaces it.
private theorem covered {r : List Nat} {rs : List (List Nat)}
    (mem : r ∈ rs) (tail : List (List Nat)) : ∃ s ∈ rs.foldr insert tail, s ⊆ r := by
  let g := fun i => decide (i ∈ r)
  have h : Permitted (rs.foldr insert tail) g := by
    induction rs with
    | nil => simp at mem
    | cons a rs ih =>
      rw [List.foldr_cons, insert_exact]
      rcases List.mem_cons.mp mem with e | m
      · subst a
        exact .inl (fun i hi => decide_eq_true hi)
      · exact .inr (ih m)
  obtain ⟨s, hs, ok⟩ := h
  exact ⟨s, hs, fun i hi => of_decide_eq_true (ok i hi)⟩

private theorem absorb (xs rs : List (List Nat))
    (h : ∀ x ∈ xs, ∃ r ∈ rs, r ⊆ x) : xs.foldr insert rs = rs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldr_cons, ih (fun y m => h y (List.mem_cons_of_mem _ m))]
    obtain ⟨r, mr, sub⟩ := h x List.mem_cons_self
    exact ite_eq_left (List.any_eq_true.mpr ⟨r, mr, decide_eq_true sub⟩)

-- A shared test has the same continuation in either context. The negative
-- branch is folded first. Every positive route adds one unnecessary site.
private def collect (c : Code) (out : Sink) (pre : List Nat) (tail : List (List Nat)) :=
  ((c.paths out).map fun p => pre ++ p.present).foldr insert tail

private theorem collect_test (i : Nat) (y n : Code) (out : Sink) (pre tail) :
    collect (.test i y n) out pre tail =
      collect y out (pre ++ [i]) (collect n out pre tail) := by
  simp [collect, Code.paths, List.foldr_append, Function.comp_def]

private theorem collect_shared (i : Nat) (k : Code) (out : Sink) (pre tail) :
    collect (.test i k k) out pre tail = collect k out pre tail := by
  rw [collect_test]
  apply absorb
  intro r hr
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
  obtain ⟨t, ht, sub⟩ := covered
    (List.mem_map_of_mem (f := fun q : Path => pre ++ q.present) hp) tail
  refine ⟨t, ht, fun j hj => ?_⟩
  simp only [List.mem_append, List.mem_singleton]
  exact (List.mem_append.mp (sub hj)).imp_left Or.inl

private theorem collect_compact (s : SharedCode) (out : Sink) (pre tail) :
    collect s.compact out pre tail = collect s.expand out pre tail := by
  induction s generalizing pre tail with
  | ret => rfl
  | test i y n ih jh =>
    rw [compact, expand, collect_test, ← jh, ← ih, ← collect_test, join]
    split
    · rename_i eq
      rw [eq, collect_shared]
    · rfl
  | shared i k ih => rw [compact, expand, collect_shared, ih]

/-- Ordered equality preserves the first obstacle, including in a larger issuer. -/
theorem basis_compact (s : SharedCode) {seen : Nat → Prop} (h : s.expand.ReadOnce seen)
    (out : Sink) : s.compact.basis out = s.expand.basis out := by
  rw [Code.basis, Code.basis, Code.supports_readOnce _ (s.readOnce h fun _ => id),
    Code.supports_readOnce _ h]
  simpa [collect, minimal] using collect_compact s out [] []

end SharedCode

theorem eval_congr (c : Code) {a b : Grants} (eq : ∀ i ∈ c.sites, a i = b i) :
    c.eval a = c.eval b := by
  induction c with
  | ret => rfl
  | test i l r ih jh =>
    simp only [Code.eval,eq i (by simp [Code.sites])]
    split
    · exact ih fun i h => eq i (by simp [Code.sites,h])
    · exact jh fun i h => eq i (by simp [Code.sites,h])

def observed (need : List Nat) (c : Code) (g : Grants) :=
  ∃ d, Below d g ∧ Holds d need ∧ c.eval d = .borrow

/-- Even a context that *only requires grants* can distinguish every
difference on the delivered permissions. The owner alone sees the upward
closure, which is generally too coarse between composed checks. -/
theorem context_exact (p q : Code) :
    (∀ need g, observed need p g ↔ observed need q g) ↔
      ∀ d, p.eval d = .borrow ↔ q.eval d = .borrow := by
  constructor
  · intro ctx g
    let need := (p.sites ++ q.sites).filter g
    have full : Holds g need := fun _ h => (List.mem_filter.mp h).2
    have agree {d : Grants} (sub : Below d g) (must : Holds d need) (i : Nat)
        (site : i ∈ p.sites ++ q.sites) : d i = g i := by
      cases h : g i
      · cases hd : d i
        · rfl
        · exact False.elim (Bool.noConfusion ((sub i hd).symm.trans h))
      · exact must i (List.mem_filter.mpr ⟨site,h⟩)
    constructor
    · intro run
      obtain ⟨d,sub,must,hit⟩ := (ctx need g).mp ⟨g,fun _ h => h,full,run⟩
      exact (eval_congr q (fun i h => agree sub must i (List.mem_append_right _ h))).symm.trans hit
    · intro run
      obtain ⟨d,sub,must,hit⟩ := (ctx need g).mpr ⟨g,fun _ h => h,full,run⟩
      exact (eval_congr p (fun i h => agree sub must i (List.mem_append_left _ h))).symm.trans hit
  · intro same need g
    exact ⟨fun ⟨d,sub,required,h⟩ => ⟨d,sub,required,(same d).mp h⟩,
           fun ⟨d,sub,required,h⟩ => ⟨d,sub,required,(same d).mpr h⟩⟩

theorem erasure_exact (c : Code) (out : Sink) :
    (∀ g, May c out g ↔ c.eval g = out) ↔
    ∀ d g, Below d g → c.eval d = out → c.eval g = out := by
  constructor
  · exact fun eq d g le h => (eq g).mp ⟨d,le,h⟩
  · exact fun mono g => ⟨fun ⟨d,le,h⟩ => mono d g le h,fun h => ⟨g,fun _ yes => yes,h⟩⟩

theorem reachable (c : Code) (out : Sink) :
    (c.basis out).isEmpty = false ↔ ∃ d, c.eval d = out := by
  rw [List.isEmpty_eq_false_iff_exists_mem]
  simpa [Permitted,Holds,May,Below] using (basis_exact c out (fun _ => true))

/-- The existing lifetime ledger binds a single footprint to each immutable
request. Refusal creates no loan. A choice between successful backing stores
requires more information than the entry identity alone. -/
def Code.footprint (c : Code) : Option Bool :=
  if (c.basis .borrow).isEmpty then some false
  else if (c.basis .separate).isEmpty then some true else none

theorem mixed_iff (c : Code) :
    c.footprint = none ↔ (∃ d, c.eval d = .borrow) ∧ (∃ e, c.eval e = .separate) := by
  rw [← reachable c .borrow,← reachable c .separate]
  cases h : (c.basis .borrow).isEmpty <;> cases j : (c.basis .separate).isEmpty <;>
    simp [Code.footprint,h,j]

theorem footprint_sound {c : Code} {owns : Bool} (fixed : c.footprint = some owns)
    (d : Grants) (issued : c.eval d ≠ .refuse) : (c.eval d == .borrow) = owns := by
  cases run : c.eval d with
  | refuse => exact False.elim (issued run)
  | separate =>
    have hs := (reachable c .separate).mpr ⟨d,run⟩
    cases hb : (c.basis .borrow).isEmpty <;> simp [Code.footprint,hb,hs] at fixed <;> subst owns
    rfl
  | borrow =>
    have hb := (reachable c .borrow).mpr ⟨d,run⟩
    cases hs : (c.basis .separate).isEmpty <;> simp [Code.footprint,hb,hs] at fixed <;> subst owns
    rfl

def east : Code := .test 0 (.ret .borrow) (.ret .refuse)
def beforeWest : Code := .test 0 (.test 1 (.ret .refuse) (.ret .borrow)) (.ret .refuse)

theorem same_owner : east.basis .borrow = beforeWest.basis .borrow := rfl

theorem different_context :
    observed [1] east (fun _ => true) ∧ ¬observed [1] beforeWest (fun _ => true) := by
  refine ⟨⟨fun _ => true,fun _ _ => rfl,fun _ _ => rfl,rfl⟩,?_⟩
  rintro ⟨d,_,west,hit⟩
  have w := west 1 List.mem_cons_self
  cases e : d 0 <;> simp [beforeWest,Code.eval,e,w] at hit

end Koto.Issuer
