import Proof.DiscoveryGroups
import Proof.ReplyBound

/-! A receipt table and an independent lower witness. Only the table
    and group layout are needed for a live comparison. -/
namespace Koto.Discovery.Replies
open Batch Rollout Notice Broadcast

def label (labels : List Nat) (i : Nat) := labels[i]?.getD 0

def validFor (size : Nat) (canShare : Nat → Nat → Bool) (labels : List Nat) (n : Nat) :=
  (labels.length == size) &&
    (List.range labels.length).all fun i =>
      decide (label labels i < n) && (List.range i).all fun j =>
        label labels i != label labels j || canShare i j

def valid (ds : List Group) (own : List Event) :=
  validFor (width ds) (compatible ds own)

def send (ds : List Group) (labels : List Nat) (a : List Event) :=
  label labels (address ds a)

/-- An owner can precompute this set of accepted labels for each
    observation of its own coordinates. A matching key need only
    dominate the observation. The actual sender lies below it. -/
def accepts (ds : List Group) (labels : List Nat) (z : Event) (v : List Event) (m : Nat) :=
  let j := address ds v
  (List.range labels.length).any fun i =>
    label labels i == m && below ds z j i

variable {rs : List Route} {own a v : List Event} {ds : List Group}
  {n i j : Nat} {labels : List Nat} {z : Event}
  {b : Batch} {p : Policy} {gs : List Gate} {es log : List Event}

theorem validFor_iff {size : Nat} {canShare : Nat → Nat → Bool} :
    validFor size canShare labels n = true ↔
    labels.length = size ∧ ∀ i, i < labels.length →
      label labels i < n ∧ ∀ j, j < i → label labels i = label labels j →
        canShare i j = true := by
  simp [validFor]
  grind

theorem valid_iff : valid ds own labels n = true ↔
    labels.length = width ds ∧ ∀ i, i < labels.length →
      label labels i < n ∧ ∀ j, j < i → label labels i = label labels j →
        compatible ds own i j = true := validFor_iff

theorem bounded (code : valid ds own labels n = true) (a : List Event) :
    send ds labels a < n :=
  ((valid_iff.mp code).2 _ ((valid_iff.mp code).1.symm ▸ limit ds a)).1

theorem share (code : valid ds own labels n = true)
    (hi : i < labels.length) (hj : j < labels.length)
    (eq : label labels i = label labels j) : compatible ds own i j = true := by
  have h := (valid_iff.mp code).2
  rcases Nat.lt_trichotomy i j with lt|rfl|gt
  · have symm := compatible_iff.mp ((h _ hj).2 _ lt eq.symm)
    exact compatible_iff.mpr fun z hz => (symm z hz).symm
  · exact compatible_iff.mpr fun _ _ => Iff.rfl
  exact (h _ hi).2 _ gt eq

theorem below_trans {k : Nat} (h : below ds z i j = true) (g : below ds z j k = true) :
    below ds z i k = true :=
  below_iff.mpr fun b hb hz =>
    Nat.le_trans (below_iff.mp h b hb hz) (below_iff.mp g b hb hz)

/-- Each owner can permanently drop a label as soon as the last
    key carrying it falls behind on a coordinate the owner observes. -/
theorem expires {m : Nat} (plan : Layout rs own ds) (hz : z ∈ own)
    (progress : Seen (watch rs [z]) a v)
    (later : accepts ds labels z v m = true) : accepts ds labels z a m = true := by
  obtain ⟨i,hi,h⟩ := List.any_eq_true.mp later
  obtain ⟨same,le⟩ := Bool.and_eq_true_iff.mp h
  exact List.any_eq_true.mpr ⟨i,hi,Bool.and_eq_true_iff.mpr ⟨same,below_trans (localOrder plan hz progress).1 le⟩⟩

/-- Among decreasing tests that accept every current report this is
    the least one, even if a rival test remembers identities. -/
theorem least {test : List Event → Nat → Prop} {m : Nat}
    (plan : Layout rs own ds) (code : valid ds own labels n = true)
    (hz : z ∈ own) (current : ∀ a, Includes (watch rs own) a → test a (send ds labels a))
    (decreasing : ∀ a c m, Seen (watch rs [z]) a c →
      test c m → test a m)
    (yes : accepts ds labels z v m = true) : test v m := by
  obtain ⟨i,hi,h⟩ := List.any_eq_true.mp yes
  have bound := List.mem_range.mp hi
  rw [(valid_iff.mp code).1] at bound
  have eq := roundtrip v plan bound
  obtain ⟨same,le⟩ := Bool.and_eq_true_iff.mp h
  apply decreasing v (sample ds v i) m (extend plan hz le)
  have hit := current _ (inside plan v i)
  rwa [send,eq,beq_iff_eq.mp same] at hit

theorem compare (plan : Layout rs own ds) (code : valid ds own labels n = true)
    (hz : z ∈ own) (prior : Seen (watch rs [z]) a v) :
    accepts ds labels z v (send ds labels a) = true ↔ Agree (watch rs [z]) a v := by
  have ha : address ds a < labels.length := by rw [(valid_iff.mp code).1]; exact limit ..
  obtain ⟨le,eq⟩ := localOrder plan hz prior
  simp only [accepts,List.any_eq_true,List.mem_range,Bool.and_eq_true,beq_iff_eq]
  constructor
  · rintro ⟨i,hi,matchLabel,fromOwner⟩
    have same := compatible_iff.mp (share code hi ha matchLabel) z hz
    exact eq.mp (below_trans fromOwner (same.mpr (below_trans le fromOwner)))
  exact fun agree => ⟨_,ha,rfl,eq.mpr agree⟩

theorem upper (wf : WellFormed b es gs)
    (plan : Layout (routes gs es log) own ds) (code : valid ds own labels n = true) :
    Central gs es log own (fun a => (⟨send ds labels a,bounded code a⟩ : Fin n)) := by
  refine ⟨fun m v z => accepts ds labels z v m.val = true,?_⟩
  intro a v _ sub _ _ z hz
  exact (compare plan code hz (fun e _ => sub e)).trans (same_iff wf).symm

/-- The verifier reconstructs the partitions from the probes. Each
    input in the resulting lower bound is a report on the actual routes. -/
theorem lower {α : Type} {other : List Event → α} {trace : List Nat}
    (ok : b.Checked p es) (wf : WellFormed b es gs) (part : PrefixOfBatch es log)
    (plan : Layout (routes gs es log) own ds)
    (checked : ReplyBound.check (compatible ds own) n trace = true)
    (works : Central gs es log own other) :
    ∃ xs : List (List Event), n ≤ xs.length ∧
      (∀ a ∈ xs, Includes (Receipt.table gs es log own) a) ∧ (xs.map other).Nodup := by
  have law := forced (v := []) plan (necessary ok wf part works)
  obtain ⟨keys,le,distinct⟩ := ReplyBound.lower (f := fun i => other (sample ds [] i)) checked law
  refine ⟨keys.map (sample ds []),by simpa,?_,by simpa [Function.comp_def]⟩
  intro a ha
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
  exact inside plan [] i

theorem install {s : Receipt.Seat} (wf : WellFormed b es gs)
    (plan : Layout (routes gs es log) own ds) (code : valid ds own labels n = true)
    (hz : z ∈ own) (path : Receipt.Path (Receipt.table gs es log [z]) {} s)
    (pending : s.moving = true)
    (sent : Receipt.rank (Receipt.table gs es log [z]) a ∈ s.replies)
    (earlier : Seen (Receipt.table gs es log [z]) a s.replica)
    (yes : accepts ds labels z s.visible (send ds labels a) = true) :
    s.closed = false ∧ Same gs es log [z] s.replica s.visible := by
  have inv := Receipt.invariant path
  have prior : Seen (Receipt.table gs es log [z]) a s.visible :=
    fun e he h => inv.observed e (inv.copied e (earlier e he h))
  have agree := (compare plan code hz prior).mp yes
  have eq : Receipt.rank (Receipt.table gs es log [z]) s.visible =
      Receipt.rank (Receipt.table gs es log [z]) a := by
    exact congrArg List.length (List.filter_congr fun e he => by simp [agree e he])
  apply Receipt.install wf path pending
  unfold Receipt.Ready
  rwa [eq]

end Koto.Discovery.Replies
