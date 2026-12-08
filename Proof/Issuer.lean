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
  deriving Repr

abbrev Grants := Nat → Bool
def Below (a b : Grants) := ∀ i, a i = true → b i = true
def Holds (g : Grants) (xs : List Nat) := ∀ i ∈ xs, g i = true

def Code.eval (g : Grants) : Code → Sink
  | .ret out => out
  | .test i yes no => if g i then yes.eval g else no.eval g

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

def Code.supports (out : Sink) (c : Code) : List (List Nat) :=
  ((c.paths out).filter Path.consistent).map fun p => p.present.eraseDups

def Permitted (rs : List (List Nat)) (g : Grants) := ∃ r ∈ rs, Holds g r
def May (c : Code) (out : Sink) (issued : Grants) :=
  ∃ delivered, Below delivered issued ∧ c.eval delivered = out

theorem supports_exact (c : Code) (out : Sink) (g : Grants) :
    Permitted (c.supports out) g ↔ May c out g := by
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
