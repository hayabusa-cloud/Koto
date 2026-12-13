import Proof.DiscoveryReplies

/-! An observer sends one reply before the owner chooses how far to
    advance the snapshot. A single legal split witnesses each conflict. -/
namespace Koto.Discovery.Snapshot
open Batch Rollout Notice Broadcast Replies

variable {b : Batch} {p : Policy} {gs : List Gate}
  {es log own allowed a c v cut tail : List Event} {z : Event}
  {α : Type} {other : List Event → α}

/-- A receiver may inspect the entire ordered history, choose any
    remaining publication and ask about all future continuations. -/
def Correct (gs : List Gate) (es log own allowed : List Event) (other : List Event → α) :=
  ∃ test : α → List Event → List Event → Event → Prop,
    ∀ a cut tail, Includes (Receipt.table gs es log own) a → Includes (cut ++ tail) a →
      PrefixOfBatch es (log ++ (cut ++ tail)) → Run gs log (cut ++ tail) →
      Seen (Receipt.table gs es log own) cut allowed →
      ∀ z ∈ own, z.id ∉ cut.map Event.id →
        (test (other a) cut tail z ↔ Same gs es (log ++ cut) [z] a tail)

/-- Credit the snapshot equally on both sides at the original routing table. -/
theorem credit (ok : b.Checked p es) (wf : WellFormed b es gs)
    (part : PrefixOfBatch es (log ++ (cut ++ tail))) (fresh : z.id ∉ cut.map Event.id) :
    Same gs es (log ++ cut) [z] a tail ↔
      Agree (Receipt.table gs es log [z]) (cut ++ a) (cut ++ tail) := by
  rw [same_iff wf]
  have row (u) : u ∈ Receipt.table gs es (log ++ cut) [z] ↔
      u.id ∉ cut.map Event.id ∧ u ∈ Receipt.table gs es log [z] := by
    unfold Receipt.table
    rw [after wf,List.filter_eq_self.mpr (fun x hx => by
      rw [List.mem_singleton.mp hx]
      exact decide_eq_true fresh)]
  constructor
  · intro h u hu
    by_cases mem : u.id ∈ cut.map Event.id
    · obtain ⟨e,he,eq⟩ := List.mem_map.mp mem
      obtain ⟨_,_,_,g,hg,_,need⟩ := (mem_watch wf).mp hu
      have same := sameEvent ok.1 e u (part.2 e (by simp [he]))
        ((wf.2 _ hg).1.2 _ (List.mem_filter.mp need).1) eq
      simp [← same,he]
    simp only [List.mem_append,h u ((row u).mpr ⟨mem,hu⟩)]
  intro h u hu
  obtain ⟨out,here⟩ := (row u).mp hu
  have missing : u ∉ cut := fun yes => out (List.mem_map.mpr ⟨u,yes,rfl⟩)
  simpa [missing] using h u here

/-- The snapshot can cover the eligible part of one report, leaving
    its fixed part as the only information the other report must have. -/
theorem opposite (ok : b.Checked p es) (wf : WellFormed b es gs)
    (part : PrefixOfBatch es log) (works : Correct gs es log own allowed other)
    (ha : Includes (Receipt.table gs es log own) a)
    (hc : Includes (Receipt.table gs es log own) c) (eq : other a = other c)
    (hz : z ∈ own)
    (base : ∀ u ∈ Receipt.table gs es log [z], u ∉ allowed → u ∈ a → u ∈ c) :
    Seen (Receipt.table gs es log [z]) c a := by
  let d := Receipt.table gs es log own
  let first := d.filter fun u => decide (u ∈ a ∧ u ∈ allowed)
  let rest := d.filter fun u => decide (u ∉ first ∧ (u ∈ a ∨ u ∈ c))
  have all (u) : u ∈ first ++ rest ↔ u ∈ a ∨ u ∈ c := by
    have ha' : u ∈ a → u ∈ d := ha u
    have hc' : u ∈ c → u ∈ d := hc u
    simp only [List.mem_append,rest,List.mem_filter,decide_eq_true_eq]
    have start : u ∈ first → u ∈ a :=
      fun h => (of_decide_eq_true (List.mem_filter.mp h).2).1
    grind
  have unique : d.Nodup := Notice.distinct ok
  have once : (first ++ rest).Nodup := by
    refine List.nodup_append.mpr ⟨unique.filter _,unique.filter _,?_⟩
    exact fun _ hx _ hy same => (of_decide_eq_true (List.mem_filter.mp hy).2).1 (same ▸ hx)
  obtain ⟨legal,run⟩ := Receipt.withdrawals (own := own) ok wf part once
    (fun u hu => ((all u).mp hu).elim (ha u) (hc u))
  have chosen : Seen d first allowed :=
    fun _ _ h => (of_decide_eq_true (List.mem_filter.mp h).2).2
  intro u hu yes
  obtain ⟨w,hw,_,g,hg,hold,_⟩ := (mem_watch wf).mp hu
  have equal := List.mem_singleton.mp hw
  subst w
  have fresh : z.id ∉ first.map Event.id := by
    intro bad
    obtain ⟨e,he,eqid⟩ := List.mem_map.mp bad
    obtain ⟨_,_,_,f,hf,_,need⟩ := (mem_watch wf).mp (List.mem_filter.mp he).1
    have down := (wf.2 _ hf).2.2.1 e.id (List.mem_map.mpr ⟨e,(List.mem_filter.mp need).1,rfl⟩)
    exact sides ok (eqid ▸ down) ((wf.2 _ hg).2.2.2 _ (List.mem_map.mpr ⟨_,hold,rfl⟩))
  obtain ⟨test,correct⟩ := works
  have left := (correct a first rest ha (fun e h => (all e).mpr (.inl h))
    legal run chosen z hz fresh).trans (credit ok wf legal fresh)
  have right := (correct c first rest hc (fun e h => (all e).mpr (.inr h))
    legal run chosen z hz fresh).trans (credit ok wf legal fresh)
  rw [eq] at left
  have pass : test (other c) first rest z := by
    apply right.mpr
    intro e here
    rw [all,List.mem_append]
    refine ⟨Or.imp_left (fun h => (of_decide_eq_true (List.mem_filter.mp h).2).1),?_⟩
    rintro (heard|known)
    · by_cases eligible : e ∈ allowed
      · exact .inl (List.mem_filter.mpr ⟨ha _ heard,decide_eq_true ⟨heard,eligible⟩⟩)
      exact .inr (base e here eligible heard)
    exact .inr known
  exact (List.mem_append.mp ((left.mp pass u hu).mpr ((all u).mpr (.inr yes)))).elim
    (fun h => (of_decide_eq_true (List.mem_filter.mp h).2).1) id

variable {rs : List Route} {ds : List Group} {g : Group} {i j n : Nat} {labels : List Nat}

/-- Shared counters suffice for fixed events. An event that can be
    credited separately needs an individually observable digit. -/
def Split (ds : List Group) (allowed : List Event) :=
  ∀ g ∈ ds, ∀ u ∈ g.sources, u ∈ allowed → g.sources = [u]

def fixed (ds : List Group) (allowed : List Event) :=
  ds.filter fun g => !g.sources.any (fun u => decide (u ∈ allowed))

theorem fixed_iff : g ∈ fixed ds allowed ↔
    g ∈ ds ∧ ∀ u ∈ g.sources, u ∉ allowed := by simp [fixed]

/-- Either the fixed projections are incomparable or the entire
    projections agree. There is no enumeration of snapshot choices. -/
def compatible (ds : List Group) (own allowed : List Event) (i j : Nat) :=
  let keep := fixed ds allowed
  own.all fun z =>
    (!below keep z i j || below ds z j i) && (!below keep z j i || below ds z i j)

theorem compatible_iff : compatible ds own allowed i j = true ↔
    ∀ z ∈ own, (below (fixed ds allowed) z i j = true → below ds z j i = true) ∧
      (below (fixed ds allowed) z j i = true → below ds z i j = true) := by
  simp [compatible]
  grind

theorem force (ok : b.Checked p es) (wf : WellFormed b es gs)
    (part : PrefixOfBatch es log) (plan : Layout (routes gs es log) own ds)
    (apart : Split ds allowed) (works : Correct gs es log own allowed other)
    (eq : other (Replies.sample ds [] i) = other (Replies.sample ds [] j)) (hz : z ∈ own)
    (le : below (fixed ds allowed) z i j = true) : below ds z j i = true := by
  apply (sample_iff (v := []) plan hz).mp
  apply opposite ok wf part works (inside plan [] i) (inside plan [] j) eq hz
  intro u hu out heard
  obtain ⟨g,hg,live,here⟩ := plan.full z hz u hu
  have keep : g ∈ fixed ds allowed := by
    refine fixed_iff.mpr ⟨hg,?_⟩
    intro e he yes
    rw [apart g hg e he yes] at here
    exact out ((List.mem_singleton.mp here).symm ▸ yes)
  exact (member plan hg here).mpr
    ((List.take_sublist_take_left (below_iff.mp le g keep live)).subset ((member plan hg here).mp heard))

theorem lower {trace : List Nat}
    (ok : b.Checked p es) (wf : WellFormed b es gs) (part : PrefixOfBatch es log)
    (plan : Layout (routes gs es log) own ds) (apart : Split ds allowed)
    (checked : ReplyBound.check (compatible ds own allowed) n trace = true)
    (works : Correct gs es log own allowed other) :
    ∃ xs : List (List Event), n ≤ xs.length ∧
      (∀ a ∈ xs, Includes (Receipt.table gs es log own) a) ∧ (xs.map other).Nodup := by
  have law (i j) (h : other (Replies.sample ds [] i) = other (Replies.sample ds [] j)) :
      compatible ds own allowed i j = true :=
    compatible_iff.mpr fun _ hz => ⟨force ok wf part plan apart works h hz,
      force ok wf part plan apart works h.symm hz⟩
  obtain ⟨keys,le,distinct⟩ := ReplyBound.lower (f := fun i => other (Replies.sample ds [] i)) checked law
  refine ⟨keys.map (Replies.sample ds []),by simpa,?_,by simpa [Function.comp_def]⟩
  intro a ha
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
  exact inside plan [] i

end Koto.Discovery.Snapshot
