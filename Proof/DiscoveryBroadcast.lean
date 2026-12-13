import Proof.DiscoveryReceipt

/-! One reply before the host chooses a publication. Every decoder can
    be made local to the selected publication without a larger alphabet. -/
namespace Koto.Discovery.Broadcast
open Batch Rollout Notice

variable {rs : List Route} {own a c v d : List Event} {z : Event}
  {b : Batch} {p : Policy} {gs : List Gate} {es log : List Event}
  {α : Type} {send : List Event → α}

def Seen (d a v : List Event) := ∀ u ∈ d, u ∈ a → u ∈ v

/-- A withdrawal known on the left and missing on the right reaches z. -/
def Reaches (rs : List Route) (a c : List Event) (z : Event) :=
  ∃ u ∈ watch rs [z], u ∈ a ∧ u ∉ c

def Balanced (rs : List Route) (own a c : List Event) :=
  ∀ z ∈ own, Reaches rs a c z ↔ Reaches rs c a z

def Proper (rs : List Route) (own : List Event) (send : List Event → α) :=
  ∀ a c, Includes (watch rs own) a → Includes (watch rs own) c →
    send a = send c → Balanced rs own a c

/-- The complete log at the roster owner can include unrelated events. -/
def Central (gs : List Gate) (es log own : List Event) (send : List Event → α) :=
  ∃ test : α → List Event → Event → Prop,
    ∀ a v, Includes (Receipt.table gs es log own) a → Includes v a →
      PrefixOfBatch es (log ++ v) → Run gs log v → ∀ z ∈ own,
        test (send a) v z ↔ Same gs es log [z] a v

/-- Only the receiver's own routed withdrawals must be current. -/
def Local (rs : List Route) (own : List Event) (send : List Event → α) :=
  ∃ test : α → Event → List Event → Prop,
    ∀ a v, Includes (watch rs own) a → ∀ z ∈ own, Seen (watch rs [z]) a v →
      (test (send a) z ((watch rs [z]).filter fun e => decide (e ∈ v)) ↔
        Agree (watch rs [z]) a v)

theorem balanced_iff : Balanced rs own a c ↔
    ∀ z ∈ own, Seen (watch rs [z]) a c ↔ Seen (watch rs [z]) c a := by
  have h (z : Event) (x y : List Event) :
      ¬ Reaches rs x y z ↔ Seen (watch rs [z]) x y := by simp [Reaches, Seen]
  unfold Balanced
  exact forall_congr' fun z => forall_congr' fun _ => by
    rw [← h z a c, ← h z c a]
    grind

theorem necessary (ok : b.Checked p es) (wf : WellFormed b es gs)
    (part : PrefixOfBatch es log) (correct : Central gs es log own send) :
    Proper (routes gs es log) own send := by
  obtain ⟨test,works⟩ := correct
  intro a c ha hc eq
  let need := Receipt.table gs es log own
  let both := need.filter fun e => decide (e ∈ a ∨ e ∈ c)
  have unique : need.Nodup := Notice.distinct ok
  have keep : Includes need both := fun _ h => (List.mem_filter.mp h).1
  obtain ⟨pv,run⟩ := Receipt.withdrawals ok wf part (unique.sublist List.filter_sublist) keep
  have mem (e) : e ∈ both ↔ e ∈ a ∨ e ∈ c := by
    refine ⟨fun h => of_decide_eq_true (List.mem_filter.mp h).2,fun h => ?_⟩
    exact List.mem_filter.mpr ⟨h.elim (ha _) (hc _),decide_eq_true h⟩
  apply balanced_iff.mpr
  intro z hz
  have left := works a both ha (fun e h => (mem e).mpr (.inl h)) pv run z hz
  have right := works c both hc (fun e h => (mem e).mpr (.inr h)) pv run z hz
  rw [eq,same_iff wf] at left
  rw [same_iff wf] at right
  have same := right.symm.trans left
  simp only [Agree,mem] at same
  unfold Seen
  grind

theorem sufficient (good : Proper rs own send) : Local rs own send := by
  refine ⟨fun m z localView => ∃ c, Includes (watch rs own) c ∧ send c = m ∧
    Agree (watch rs [z]) c localView,?_⟩
  intro a v ha z hz prior
  constructor
  · rintro ⟨c,hc,eq,matchView⟩
    have same (e) (he : e ∈ watch rs [z]) : e ∈ c ↔ e ∈ v := by
      simpa [he] using matchView e he
    have back := ((balanced_iff.mp (good _ _ ha hc eq.symm)) z hz).mp
      (fun e he h => (same e he).mpr (prior e he h))
    exact fun e he => ⟨prior e he,fun h => back e he ((same e he).mpr h)⟩
  intro agree
  exact ⟨a,ha,rfl,fun e he => by simpa [he] using agree e he⟩

theorem global (wf : WellFormed b es gs)
    (loc : Local (routes gs es log) own send) : Central gs es log own send := by
  obtain ⟨test,works⟩ := loc
  refine ⟨fun m v z => test m z ((Receipt.table gs es log [z]).filter fun e => decide (e ∈ v)),?_⟩
  intro a v ha sub _ _ z hz
  exact (works _ _ ha _ hz (fun e _ => sub e)).trans (same_iff wf).symm

theorem central_iff (ok : b.Checked p es) (wf : WellFormed b es gs)
    (part : PrefixOfBatch es log) :
    Central gs es log own send ↔ Proper (routes gs es log) own send :=
  ⟨necessary ok wf part,fun h => global wf (sufficient h)⟩

theorem local_iff (ok : b.Checked p es) (wf : WellFormed b es gs)
    (part : PrefixOfBatch es log) :
    Local (routes gs es log) own send ↔ Central gs es log own send :=
  ⟨global wf,fun h => sufficient (necessary ok wf part h)⟩

/-- A fixed message can be checked for any union of publications by
    checking each publication separately. -/
theorem together {xs ys} :
    Balanced rs (xs ++ ys) a c ↔ Balanced rs xs a c ∧ Balanced rs ys a c := by
  simp only [Balanced,List.mem_append]
  grind

theorem row {us : List Event} (hz : z ∈ us) {e} (he : e ∈ watch rs [z]) : e ∈ watch rs us := by
  simp only [watch,List.mem_map,List.mem_filter,List.any_eq_true,
    decide_eq_true_eq,List.mem_singleton] at he ⊢
  obtain ⟨r,⟨hr,_,h,rfl⟩,rfl⟩ := he
  exact ⟨r,⟨hr,_,h,hz⟩,rfl⟩

/-- Combining two correct encoders gives a correct encoder for the union.
    Filter before encoding, since each code has a different domain. -/
def restrict (rs : List Route) (own a : List Event) :=
  a.filter fun e => decide (e ∈ watch rs own)

theorem compose {xs ys} {β : Type} {other : List Event → β}
    (left : Proper rs xs send) (right : Proper rs ys other) :
    Proper rs (xs ++ ys) fun s => (send (restrict rs xs s), other (restrict rs ys s)) := by
  have inside (us s) : Includes (watch rs us) (restrict rs us s) :=
    fun _ h => of_decide_eq_true (List.mem_filter.mp h).2
  have lift (us : List Event) (x y : List Event)
      (bal : Balanced rs us (restrict rs us x) (restrict rs us y)) : Balanced rs us x y := by
    intro z hz
    have sub {e} (he : e ∈ watch rs [z]) := row hz he
    specialize bal z hz
    simp only [Reaches,restrict,List.mem_filter,decide_eq_true_eq] at bal
    unfold Reaches
    grind
  intro a c _ _ eq
  obtain ⟨l,r⟩ := Prod.mk.inj eq
  exact together.mpr ⟨lift xs a c (left _ _ (inside _ _) (inside _ _) l),
    lift ys a c (right _ _ (inside _ _) (inside _ _) r)⟩

end Koto.Discovery.Broadcast
