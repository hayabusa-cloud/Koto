import FurlFlow

/-! The receiver waits for any readable port in a set determined by
its own observation. It cannot inspect, skip or park a later packet.
A later send can be visible if the correct packet must be in front. -/
namespace Koto.FurlHead
open FurlFlow

variable {P : Type} (f : Flow) (port : Nat → P) (watch : Nat → P → Prop)

def OnTime := ∀ i, watch i (port i)

def Protected :=
  ∀ i j, i < j → watch i (port j) →
    f.paid i j ∨ (f.issued i j ∧ port i = port j)

def Safe := OnTime port watch ∧ Protected f port watch

def Visible :=
  ∀ c, Legal f c → ∀ j, pending c j → watch c.next (port j) →
    c.sent c.next ∧ port c.next = port j

theorem active (ok : Protected f port watch) : Visible f port watch := by
  intro c h j m w
  rcases Nat.eq_or_lt_of_le m.2 with e|lt
  · rw [e]
    exact ⟨m.1,rfl⟩
  rcases ok _ _ lt w with p|⟨a,b⟩
  · exact False.elim (Nat.lt_irrefl _ (h.received _ _ m.1 p))
  exact ⟨h.closed _ _ m.1 a,b⟩

theorem necessary (h : Visible f port watch) : Protected f port watch := by
  intro i j lt w
  by_cases p : f.paid i j
  · exact .inl p
  have m := h _ (witness f i j p) j ⟨.inr (.inl rfl),Nat.le_of_lt lt⟩ w
  exact .inr ⟨(m.1.resolve_left (Nat.lt_irrefl i)).resolve_left (Nat.ne_of_lt lt),m.2⟩

theorem exact : Safe f port watch ↔ OnTime port watch ∧ Visible f port watch :=
  and_congr_right fun _ => ⟨active _ _ _,necessary _ _ _⟩

/-- No two sends to the same queue can race, even when two different
senders can race to the same participant. -/
theorem ordered (h : Safe f port watch) {i j} (lt : i < j) (eq : port i = port j) :
    f.issued i j := by
  have a := h.1 i
  rw [eq] at a
  exact (h.2 i j lt a).elim f.post And.left

theorem tail (h : Safe f port watch) (c) (legal : Legal f c)
    (j) (ok : Can f c j) (i) (sent : c.sent i) (same : port i = port j) : i < j := by
  rcases Nat.lt_trichotomy i j with l|e|l
  · exact l
  · exact False.elim (ok.1 (e ▸ sent))
  exact False.elim (ok.1 (legal.closed j i sent (ordered _ _ _ h l same.symm)))

end Koto.FurlHead
