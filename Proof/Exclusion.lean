import Proof.Issuer
import Proof.ReleaseCost

/-! A resource may have several physical users and several ways to observe
their references. A reference to an independent entry can keep an observation
busy. Work out which observations can distinguish all possible borrowers. -/
namespace Koto.Exclusion

structure Entry where
  borrows : Bool
  pins : List Nat
  deriving DecidableEq, Repr

/-- Include every version that could have created a live holder or could
still act for this incarnation. -/
def fromCode (versions : List Issuer.Code) (pins : List Nat) : Entry :=
  ⟨versions.any (fun c => !(c.basis .borrow).isEmpty), pins⟩

theorem source_exact (vs : List Issuer.Code) (ps : List Nat) :
    (fromCode vs ps).borrows = true ↔ ∃ c ∈ vs, ∃ d, c.eval d = .borrow := by
  simp only [fromCode,List.any_eq_true,Bool.not_eq_true',Issuer.reachable]

def occupied (holders : List Entry) (p : Nat) : Bool :=
  holders.any fun e => e.pins.contains p
def clear (holders : List Entry) : Bool := holders.all fun e => !e.borrows
def independent (entries : List Entry) := entries.filter fun e => !e.borrows
def usable (entries : List Entry) (p : Nat) := !(occupied (independent entries) p)
def needs (entries : List Entry) := (entries.filter Entry.borrows).map fun e => e.pins.filter (usable entries)

def Hits (groups : List (List Nat)) (probes : List Nat) :=
  ∀ g ∈ groups, ∃ p ∈ g, p ∈ probes
def InSome (plans : List (List Nat)) (probes : List Nat) := ∃ xs ∈ plans, xs ⊆ probes

theorem hits_iff (es : List Entry) (ps : List Nat) :
    Hits (needs es) ps ↔ ∀ e ∈ es, e.borrows = true →
      ∃ p ∈ e.pins, usable es p = true ∧ p ∈ ps := by
  constructor
  · intro hit e he hb
    obtain ⟨p,hm,hp⟩ := hit _ (List.mem_map_of_mem (f := fun x : Entry => x.pins.filter (usable es))
      (List.mem_filter.mpr ⟨he,hb⟩))
    exact ⟨p,(List.mem_filter.mp hm).1,(List.mem_filter.mp hm).2,hp⟩
  · intro hit g hg
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hg
    obtain ⟨p,hp,yes,mem⟩ := hit e (List.mem_filter.mp he).1 (List.mem_filter.mp he).2
    exact ⟨p,List.mem_filter.mpr ⟨hp,yes⟩,mem⟩

private theorem usable_append (es fs : List Entry) (p : Nat) :
    usable (es++fs) p = (usable es p && usable fs p) := by
  simp [usable,occupied,independent,List.filter_append,List.any_append,Bool.not_or]

/-- Each component must still be distinguishable after the other's
independent entries have occupied their ranges. -/
theorem composition (es fs : List Entry) (ps : List Nat) :
    Hits (needs (es++fs)) ps ↔
    Hits (needs es) (ps.filter (usable fs)) ∧ Hits (needs fs) (ps.filter (usable es)) := by
  simp only [hits_iff,List.mem_filter,usable_append,Bool.and_eq_true]
  constructor
  · intro both
    constructor
    · intro e mem hb
      obtain ⟨p,pin,⟨l,r⟩,probe⟩ := both e (List.mem_append_left _ mem) hb
      exact ⟨p,pin,l,probe,r⟩
    · intro e mem hb
      obtain ⟨p,pin,⟨l,r⟩,probe⟩ := both e (List.mem_append_right _ mem) hb
      exact ⟨p,pin,r,probe,l⟩
  · intro ⟨left,right⟩ e mem hb
    rcases List.mem_append.mp mem with h | h
    · obtain ⟨p,pin,l,probe,r⟩ := left e h hb
      exact ⟨p,pin,⟨l,r⟩,probe⟩
    · obtain ⟨p,pin,r,probe,l⟩ := right e h hb
      exact ⟨p,pin,⟨l,r⟩,probe⟩

private theorem added_probe (es : List Entry) (p : Nat) (ps : List Nat) :
    Hits (needs (es++[⟨true,[p]⟩])) ps ↔ Hits (needs es) ps ∧ p ∈ ps ∧ usable es p = true := by
  rw [composition]
  have clean : usable [⟨true,[p]⟩] = fun _ => true := rfl
  have one (xs : List Nat) : Hits (needs [⟨true,[p]⟩]) xs ↔ p ∈ xs := by
    simp [Hits,needs,clean]
  have allPins : ps.filter (fun _ => true) = ps := List.filter_eq_self.mpr (by simp)
  simp [one,clean,allPins]

/-- This is the entire observable interface for composition. The local
decision and, whenever a decision is possible, the mask from independent
entries are individually necessary. A single borrowing entry witnesses
any missing bit of that mask. -/
theorem interface_exact (es fs : List Entry) :
    (∀ ctx ps, Hits (needs (es++ctx)) ps ↔ Hits (needs (fs++ctx)) ps) ↔
    (∀ ps, Hits (needs es) ps ↔ Hits (needs fs) ps) ∧
    ((∃ ps, Hits (needs es) ps) → ∀ p, usable es p = usable fs p) := by
  constructor
  · intro same
    have localEq (ps) : Hits (needs es) ps ↔ Hits (needs fs) ps := by simpa using same [] ps
    refine ⟨localEq,?_⟩
    rintro ⟨ps,works⟩ p
    have extra : Hits (needs es) (p::ps) := by
      intro g member
      obtain ⟨q,hq,hp⟩ := works g member
      exact ⟨q,hq,List.mem_cons_of_mem _ hp⟩
    have check := same [⟨true,[p]⟩] (p::ps)
    simp only [added_probe,extra,(localEq _).mp extra,List.mem_cons_self,true_and] at check
    exact Bool.eq_iff_iff.mpr check
  · intro ⟨same,mask⟩ ctx ps
    rw [composition,composition,same]
    by_cases existsPlan : ∃ qs, Hits (needs es) qs
    · rw [funext (mask existsPlan)]
    · have unavailable : ¬ Hits (needs fs) (ps.filter (usable ctx)) :=
        fun h => existsPlan ⟨_,(same _).mpr h⟩
      simp [unavailable]

private theorem prune (plans : List (List Nat)) (probes : List Nat) :
    InSome (Issuer.minimal plans) probes ↔ InSome plans probes := by
  simpa [InSome,Issuer.Permitted,Issuer.Holds,List.subset_def] using
    Issuer.minimal_exact plans probes.contains

/-- Each borrowing entry needs one unmasked probe. At each step discard
supersets: every remaining obligation can reuse a previously chosen probe. -/
def transversals : List (List Nat) → List (List Nat)
  | [] => [[]]
  | g :: gs =>
    let rest := transversals gs
    Issuer.minimal (g.flatMap fun p => rest.map (p :: ·))

theorem transversal_exact (groups : List (List Nat)) (ps : List Nat) :
    InSome (transversals groups) ps ↔ Hits groups ps := by
  induction groups with
  | nil => simp [transversals,InSome,Hits]
  | cons g gs ih =>
    rw [transversals,prune]
    constructor
    · rintro ⟨_,mem,sub⟩
      obtain ⟨p,hp,hm⟩ := List.mem_flatMap.mp mem
      obtain ⟨tail,ht,rfl⟩ := List.mem_map.mp hm
      intro s hs
      rcases List.mem_cons.mp hs with rfl | h
      · exact ⟨p,hp,sub List.mem_cons_self⟩
      · exact (ih.mp ⟨tail,ht,fun _ hm => sub (List.mem_cons_of_mem _ hm)⟩) s h
    · intro hit
      obtain ⟨p,hp,inPs⟩ := hit g List.mem_cons_self
      obtain ⟨tail,ht,sub⟩ := ih.mpr (fun s h => hit s (List.mem_cons_of_mem _ h))
      exact ⟨p::tail, List.mem_flatMap.mpr ⟨p,hp,List.mem_map.mpr ⟨tail,ht,rfl⟩⟩,
        fun _ hm => (List.mem_cons.mp hm).elim (fun eq => eq ▸ inPs) (fun h => sub h)⟩

def plans (es : List Entry) := (transversals (needs es)).map List.eraseDups
def minimum (es : List Entry) := (plans es).minOn? List.length

theorem plans_exact (es : List Entry) (ps : List Nat) :
    InSome (plans es) ps ↔ Hits (needs es) ps := by
  rw [← transversal_exact]
  constructor
  · rintro ⟨xs,hx,sub⟩
    obtain ⟨raw,hr,rfl⟩ := List.mem_map.mp hx
    exact ⟨raw,hr,fun _ h => sub (List.mem_eraseDups.mpr h)⟩
  · rintro ⟨xs,hx,sub⟩
    exact ⟨xs.eraseDups,List.mem_map_of_mem hx,fun _ h => sub (List.mem_eraseDups.mp h)⟩

private theorem distinct (xs : List Nat) : xs.eraseDups.Nodup := by
  cases xs with
  | nil => exact .nil
  | cons x rest =>
    rw [List.eraseDups_cons,List.nodup_cons]
    exact ⟨by simp,distinct _⟩
termination_by xs.length
decreasing_by
  have := List.length_filter_le (fun (y : Nat) => !(y == x)) rest
  simp only [List.length_cons]
  omega

theorem plan_distinct {es ps} (h : ps ∈ plans es) : ps.Nodup := by
  obtain ⟨raw,_,rfl⟩ := List.mem_map.mp h
  exact distinct raw

private theorem independent_clear (es : List Entry) : clear (independent es) = true := by
  simp [clear,independent,List.all_eq_true]

theorem occupied_iff (xs : List Entry) (p : Nat) :
    occupied xs p = true ↔ ∃ e ∈ xs, p ∈ e.pins := by simp [occupied]

/-- On the state containing all independent entries, adding a borrower
changes a probe exactly when that borrower carries it and no independent
entry already occupies it. -/
theorem masked {es : List Entry} {e : Entry} (borrows : e.borrows = true) (ps : List Nat)
    (blind : ∀ p ∈ ps, p ∈ e.pins → usable es p = false) :
    (∀ p ∈ ps, occupied (independent es) p = occupied (e::independent es) p) ∧
    clear (independent es) = true ∧ clear (e::independent es) = false := by
  refine ⟨?_,independent_clear es,by simp [clear,borrows]⟩
  intro p hp
  by_cases held : p ∈ e.pins
  · have yes : occupied (independent es) p = true := by simpa [usable] using blind p hp held
    simp [occupied,List.any_cons,held] at yes ⊢
    exact yes
  · simp [occupied,held]

/-- The exact fixed-state release test ignores probes that an independent
entry can keep busy. Arbitrary numbers of equivalent live references are
allowed. -/
theorem decision {es xs : List Entry} {ps : List Nat} (listed : xs ⊆ es)
    (hit : Hits (needs es) ps) :
    (ps.filter (usable es)).all (fun p => !(occupied xs p)) = clear xs := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true,Bool.not_eq_true',List.mem_filter,clear]
  constructor
  · intro no e mem
    cases h : e.borrows
    · rfl
    · obtain ⟨p,hp,clean,inPs⟩ := (hits_iff ..).mp hit e (listed mem) h
      exact Bool.noConfusion ((no p ⟨inPs,clean⟩).symm.trans ((occupied_iff ..).mpr ⟨e,mem,hp⟩))
  · intro safe p desc
    cases h : occupied xs p
    · rfl
    · obtain ⟨e,mem,pin⟩ := (occupied_iff ..).mp h
      have maskedPin := (occupied_iff (independent es) p).mpr
        ⟨e,List.mem_filter.mpr ⟨listed mem,by simp [safe e mem]⟩,pin⟩
      simp [usable,maskedPin] at desc

def profile (holders : List Entry) (p : Nat) : Nat := if occupied holders p then 0 else 1

theorem adaptive_required (es : List Entry) (test : Lifetime.CounterTest Nat)
    (correct : ∀ xs, xs ⊆ es → test.eval (profile xs) = clear xs) :
    Hits (needs es) (test.reads (profile (independent es))) := by
  apply (hits_iff ..).mpr
  intro e he hb
  apply Classical.byContradiction
  intro missing
  let good := independent es
  let seen := test.reads (profile good)
  have blind (p) (hs : p ∈ seen) (hp : p ∈ e.pins) : usable es p = false := by
    cases h : usable es p
    · rfl
    · exact False.elim (missing ⟨p,hp,h,hs⟩)
  obtain ⟨same,pass,fail⟩ := masked hb seen blind
  have accepts := test.agree (profile good) (profile (e::good))
    (fun p h => by simp [profile,same p h,good])
  have sub : good ⊆ es := fun _ h => (List.mem_filter.mp h).1
  have plus : e::good ⊆ es := fun _ h => (List.mem_cons.mp h).elim (fun eq => eq ▸ he) (fun h => sub h)
  rw [correct _ sub, correct _ plus, pass, fail] at accepts
  contradiction

theorem minimum_spec {es : List Entry} {best : List Nat} (selected : minimum es = some best) :
    Hits (needs es) best ∧ ∀ ps, Hits (needs es) ps → best.length ≤ ps.length := by
  have mem := List.minOn?_mem selected
  refine ⟨(plans_exact ..).mp ⟨best,mem,fun _ h => h⟩,?_⟩
  intro ps hit
  obtain ⟨xs,hx,sub⟩ := (plans_exact es ps).mpr hit
  have cheapest : best.length ≤ xs.length := by
    rw [← List.minOn_eq_of_minOn?_eq_some selected]
    exact List.apply_minOn_le_of_mem (f := List.length) hx
  exact Nat.le_trans cheapest ((plan_distinct hx).length_le_of_subset sub)

theorem minimum_adaptive {es : List Entry} {best : List Nat} (selected : minimum es = some best)
    (test : Lifetime.CounterTest Nat) (correct : ∀ xs, xs ⊆ es → test.eval (profile xs) = clear xs) :
    best.length ≤ (test.reads (profile (independent es))).length :=
  (minimum_spec selected).2 _ (adaptive_required es test correct)

def tests (es : List Entry) (ps : List Nat) :=
  (ps.filter (usable es)).map fun p => (p,(1 : Nat))

theorem compiled {es ps} (hit : Hits (needs es) ps) (xs : List Entry) (listed : xs ⊆ es) :
    (Lifetime.tableTest (tests es ps)).eval (profile xs) = clear xs := by
  rw [Lifetime.tableTest_correct, ← decision listed hit]
  simp only [Lifetime.releaseReady,tests,List.all_map]
  apply List.all_congr rfl
  intro p
  cases h : occupied xs p <;> simp [profile,h]

private theorem reads_le (rows : List (Nat × Nat)) (f : Nat → Nat) :
    ((Lifetime.tableTest rows).reads f).length ≤ rows.length := by
  induction rows with
  | nil => exact Nat.le_refl 0
  | cons row rest ih =>
    obtain ⟨p,n⟩ := row
    by_cases enough : n ≤ f p <;> simp [Lifetime.tableTest,Lifetime.CounterTest.reads,enough,ih]

theorem compiled_bound (es : List Entry) (ps : List Nat) (xs : List Entry) :
    ((Lifetime.tableTest (tests es ps)).reads (profile xs)).length ≤ ps.length := by
  apply Nat.le_trans (reads_le _ _)
  simpa [tests] using List.length_filter_le (usable es) ps

theorem impossible {es : List Entry} (missing : minimum es = none) :
    ¬∃ test : Lifetime.CounterTest Nat, ∀ xs, xs ⊆ es → test.eval (profile xs) = clear xs := by
  rintro ⟨test,exactness⟩
  obtain ⟨_,mem,_⟩ := (plans_exact ..).mpr (adaptive_required es test exactness)
  have present : (minimum es).isSome := List.isSome_minOn?_of_mem mem
  simp [missing] at present

def Correct (es : List Entry) (test : Lifetime.CounterTest Nat) :=
  ∀ xs, xs ⊆ es → test.eval (profile xs) = clear xs

/-- The two possible results of the offline compiler. Its direct test attains
the worst-case lower bound for all deterministic adaptive readers. -/
theorem certified (es : List Entry) :
    match minimum es with
    | none => ¬∃ test, Correct es test
    | some ps =>
      Correct es (Lifetime.tableTest (tests es ps)) ∧
      (∀ xs, ((Lifetime.tableTest (tests es ps)).reads (profile xs)).length ≤ ps.length) ∧
      ∀ test, Correct es test → ps.length ≤ (test.reads (profile (independent es))).length := by
  split
  · exact impossible (by assumption)
  · rename_i ps chosen
    exact ⟨compiled (minimum_spec chosen).1,compiled_bound es ps,minimum_adaptive chosen⟩

def fullyMasked (es : List Entry) (e : Entry) := e.borrows && !e.pins.any (usable es)

theorem masked_iff (es : List Entry) : minimum es = none ↔ es.any (fullyMasked es) = true := by
  constructor
  · intro no
    apply Classical.byContradiction
    intro missing
    let allPins := es.flatMap Entry.pins
    have hit : Hits (needs es) allPins := by
      apply (hits_iff ..).mpr
      intro e member borrows
      cases available : e.pins.any (usable es)
      · exact False.elim (missing (List.any_eq_true.mpr ⟨e,member,by simp [fullyMasked,borrows,available]⟩))
      · obtain ⟨p,pin,clean⟩ := List.any_eq_true.mp available
        exact ⟨p,pin,clean,List.mem_flatMap.mpr ⟨e,member,pin⟩⟩
    exact (impossible no) ⟨_,compiled hit⟩
  · intro hidden
    obtain ⟨e,member,condition⟩ := List.any_eq_true.mp hidden
    simp only [fullyMasked,Bool.and_eq_true,Bool.not_eq_true'] at condition
    cases choice : minimum es with
    | none => rfl
    | some ps =>
      obtain ⟨p,pin,clean,_⟩ := (hits_iff ..).mp (minimum_spec choice).1 e member condition.1
      exact False.elim (Bool.noConfusion (condition.2.symm.trans (List.any_eq_true.mpr ⟨p,pin,clean⟩)))

theorem no_repair {es} (no : minimum es = none) (fs : List Entry) : minimum (es++fs) = none := by
  cases choice : minimum (es++fs) with
  | none => rfl
  | some ps =>
    have left := ((composition ..).mp (minimum_spec choice).1).1
    exact False.elim ((impossible no) ⟨_,compiled left⟩)

end Koto.Exclusion
