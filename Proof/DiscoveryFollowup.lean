import Proof.DiscoveryPartners

/-! An observer sends a label now and can answer one predetermined
    Boolean later. The new owner may know any subset of its notices. -/
namespace Koto.Discovery.Pairing
open Batch Rollout Notice Broadcast Replies

variable {rs : List Route} {ds : List Group} {own allowed a b domain : List Event}
  {n i j : Nat} {α : Type} {encode : List Event → α} {tell : List Event → Bool}

/-- The response depends only on the original report. The owner can
    then decide every later row with its own observations and credits. -/
def Resolves (domain : List Event) (encode : List Event → α) (tell : List Event → Bool) :=
  ∃ read : α → Bool → List Event → List Event → List Event → Prop,
    ∀ a, Includes domain a → ∀ row v cut, Seen row a v → Seen row cut v →
      (read (encode a) (tell a) row v cut ↔ Agree row (cut ++ a) v)

/-- On the full row, supplying all notices except one tests whether
    that particular notice was in the report. -/
theorem separates (ok : Resolves domain encode tell)
    (ha : Includes domain a) (hb : Includes domain b)
    (labelEq : encode a = encode b) (bitEq : tell a = tell b) : Agree domain a b := by
  obtain ⟨read,works⟩ := ok
  intro e here
  let cut := domain.filter (· != e)
  have test (x) (hx : Includes domain x) :
      read (encode x) (tell x) domain domain cut ↔ e ∈ x := by
    rw [works x hx _ _ _ (fun _ h _ => h) (fun _ h _ => h)]
    constructor
    · intro yes
      have mem := List.mem_append.mp ((yes e here).mpr here)
      exact mem.resolve_left (by simp [cut])
    intro yes u hu
    refine ⟨fun _ => hu,fun _ => List.mem_append.mpr ?_⟩
    by_cases eq : u = e
    · exact Or.inr (eq.symm ▸ yes)
    exact Or.inl (List.mem_filter.mpr ⟨hu,bne_iff_ne.mpr eq⟩)
  rw [← test a ha,← test b hb,labelEq,bitEq]

abbrev Slots := List (Nat × Nat)

def entry (slots : Slots) (m : Nat) := slots[m]?.getD (0,0)

def answer (labels : List Nat) (slots : Slots) (i : Nat) :=
  i != (entry slots (label labels i)).1

def decode (slots : Slots) (m : Nat) (bit : Bool) :=
  if bit then (entry slots m).2 else (entry slots m).1

def inverse (ds : List Group) (labels : List Nat) (slots : Slots) :=
  (List.range (width ds)).all fun i =>
    decode slots (label labels i) (answer labels slots i) == i

variable {labels : List Nat} {slots : Slots}

theorem decoded (one : Binary ds) (plan : Layout rs own ds)
    (inv : inverse ds labels slots = true) (ha : Includes (watch rs own) a) (e : Event) :
    e ∈ Replies.sample ds [] (decode slots (Replies.send ds labels a)
      (answer labels slots (address ds a))) ↔ e ∈ a := by
  have key := beq_iff_eq.mp (List.all_eq_true.mp inv _ (List.mem_range.mpr (limit ds a)))
  rw [Replies.send,key]
  have scope := inside plan [] (address ds a)
  by_cases h : e ∈ watch rs own
  · exact recover one plan (roundtrip [] plan (limit ds a)) e h
  exact ⟨fun mem => False.elim (h (scope _ mem)),fun mem => False.elim (h (ha _ mem))⟩

theorem resolves (one : Binary ds) (plan : Layout rs own ds)
    (inv : inverse ds labels slots = true)
    (bound : ∀ a, Replies.send ds labels a < n) :
    Resolves (watch rs own) (fun a => (⟨Replies.send ds labels a,bound a⟩ : Fin n))
      (fun a => answer labels slots (address ds a)) := by
  refine ⟨fun m bit row v cut =>
    Agree row (cut ++ Replies.sample ds [] (decode slots m.val bit)) v,?_⟩
  intro x hx row v cut _ _
  simp only [Agree,List.mem_append,decoded one plan inv hx]

/-- Check one slot per key. The two values are the original key
    and its computed partner, in increasing order. -/
def check (ds : List Group) (allowed : List Event) (labels : List Nat)
    (slots : Slots) (n : Nat) :=
  labels.length == width ds && slots.length == n &&
    (List.range (width ds)).all fun i =>
      let m := label labels i
      let b := answer labels slots i
      decide (m < n) && decode slots m b == i &&
        decode slots m (!b) == partner ds allowed i

theorem valid (one : Binary ds) (plan : Layout rs own ds)
    (checked : check ds allowed labels slots n = true) :
    Snapshot.valid ds own allowed labels n = true ∧ inverse ds labels slots = true := by
  simp only [check,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,List.mem_range,
    decide_eq_true_eq] at checked
  obtain ⟨⟨size,_⟩,keys⟩ := checked
  refine ⟨validFor_iff.mpr ⟨size,?_⟩,List.all_eq_true.mpr fun i hi =>
    beq_iff_eq.mpr (keys i (List.mem_range.mp hi)).1.2⟩
  intro i hi
  rw [size] at hi
  obtain ⟨⟨within,here⟩,other⟩ := keys i hi
  refine ⟨within,fun j lt same => ?_⟩
  have there := (keys j (Nat.lt_trans lt hi)).1.2
  rw [← same] at there
  have ne : answer labels slots j ≠ answer labels slots i := by
    intro eq
    rw [eq,here] at there
    exact (Nat.ne_of_gt lt) there
  have opp : answer labels slots j = !(answer labels slots i) := by grind
  rw [opp,other] at there
  rw [← there]
  exact paired one plan

def singletons (ds : List Group) (allowed : List Event) :=
  (List.range (width ds)).filter (alone ds allowed)

/-- Each report needs one distinct label and bit combination.
    An isolated report also excludes its label's other combination. -/
theorem capacity {keys single : List α} {code : α → Fin n × Bool}
    (distinct : keys.Nodup) (isolated : single.Nodup)
    (sep : ∀ i ∈ keys, ∀ j ∈ keys, code i = code j → i = j)
    (inRange : single ⊆ keys)
    (only : ∀ i ∈ single, ∀ j ∈ keys, (code i).1 = (code j).1 → i = j) :
    keys.length + single.length ≤ 2 * n := by
  let unused (i : α) := ((code i).1,!(code i).2)
  let xs := keys.map code ++ single.map unused
  have unique : xs.Nodup := by
    apply List.nodup_append.mpr
    refine ⟨List.pairwise_map.mpr ?_,List.pairwise_map.mpr ?_,?_⟩
    · exact List.Pairwise.imp_of_mem (fun ha hb ne eq => ne (sep _ ha _ hb eq)) distinct
    · exact List.Pairwise.imp_of_mem (fun ha hb ne eq => ne
        (only _ ha _ (inRange hb) (by have same := congrArg Prod.fst eq; exact same))) isolated
    intro x hx y hy eq
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hy
    have first := congrArg Prod.fst eq.symm
    have same := only j hj i hi first
    subst j
    have bitEq := congrArg Prod.snd eq
    change (code i).2 = !(code i).2 at bitEq
    simp at bitEq
  let row (b : Bool) := (List.finRange n).map (fun m => (m,b))
  have sub : xs ⊆ row false ++ row true := by
    rintro ⟨m,b⟩ _
    cases b <;> simp [row]
  simpa [xs,row,Nat.two_mul] using unique.length_le_of_subset sub

theorem minimum {b : Batch} {p : Policy} {es log : List Event} {gs : List Gate}
    {other : List Event → Fin n} (ok : b.Checked p es) (wf : WellFormed b es gs)
    (part : PrefixOfBatch es log) (one : Binary ds)
    (plan : Layout (routes gs es log) own ds) (apart : Snapshot.Split ds allowed)
    (works : Snapshot.Correct gs es log own allowed other)
    (future : Resolves (Receipt.table gs es log own) other tell) :
    width ds + (singletons ds allowed).length ≤ 2 * n := by
  let report (i : Nat) := Replies.sample ds [] i
  let code (i : Nat) := (other (report i),tell (report i))
  suffices (List.range (width ds)).length + (singletons ds allowed).length ≤ 2 * n by
    simpa using this
  apply capacity (code := code) List.nodup_range (List.nodup_range.filter _)
  · simp only [List.mem_range]
    intro i hi j hj eq
    have same := separates future (inside plan [] i) (inside plan [] j)
      (congrArg Prod.fst eq) (congrArg Prod.snd eq)
    have keys : address ds (report i) = address ds (report j) := by
      apply address_of_counts plan (limit _ _)
      intro g hg
      rw [digit plan _ hg,Group.count,Group.count]
      have hit : ∀ e ∈ g.sources, e ∈ report i ↔ e ∈ report j :=
        fun e he => same e (plan.inside g hg e he)
      unfold Receipt.rank
      rw [List.filter_congr (l := g.sources) (p := fun e => decide (e ∉ report i))
        (q := fun e => decide (e ∉ report j)) (fun e h => by simp only [hit e h])]
    exact (roundtrip [] plan hi).symm.trans (keys.trans (roundtrip [] plan hj))
  · exact fun _ h => (List.mem_filter.mp h).1
  intro i hi j hj eq
  obtain ⟨index,aloneAt⟩ := List.mem_filter.mp hi
  apply forced one plan (List.mem_range.mp index) (List.mem_range.mp hj) aloneAt
  exact Snapshot.compatible_iff.mpr fun _ hz =>
    ⟨Snapshot.force ok wf part plan apart works eq hz,
      Snapshot.force ok wf part plan apart works eq.symm hz⟩

end Koto.Discovery.Pairing
