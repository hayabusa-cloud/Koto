import Proof.SurfaceExecution
import Proof.ServiceChange

/-! A comparison at the poll ABI and a separate time contract for a
    recurring service. Poll costs do not imply a scheduling guarantee. -/
namespace Koto.Polling

open Branch (Program Reply Represents Code)
open BranchExecution (Event)
open EndpointTarget (Row table actionTag)
open Installed (Ready view replay dispatch)

/-- A price may select one operation, one outcome, or a particular
    payload and progress report. -/
abbrev Price := Nat → Reply → Nat

def offer : Program → Nat
  | .pure v => EndpointTarget.valueTag v
  | .seq a _ => actionTag a
  | .receive .. => actionTag (.recv .bool)

/-- Handwritten control. A noncommit repeats the same instruction. -/
def direct (bill : Price) : Program → List Reply → Nat
  | _, [] => 0
  | p, r :: rs =>
    bill (offer p) r + direct bill
      (if r.observation.control = .ok then EndpointBehavior.next p r.value else p) rs

/-- Dispatch charges the instruction actually fetched, independently of
    the source offer and the action named in the host recording. -/
def meter (bill : Price) (rows : List Row) : Nat → List Reply → Option (Nat × Nat)
  | pc, [] => some (pc,0)
  | pc, r :: rs => do
    let row ← rows[pc]?
    let (last, n) ← meter bill rows (row.next pc (r.observation.control == .ok) r.value) rs
    return (last,bill row.offer r + n)

theorem fetch (rep : Represents code pc p) (r : Reply) :
    ∃ row, (table code)[pc]? = some row ∧ row.offer = offer p ∧
      Represents code (row.next pc (r.observation.control == .ok) r.value)
        (if r.observation.control = .ok then EndpointBehavior.next p r.value else p) := by
  have casesOn (row : Row)
      (yes : Represents code row.yes (EndpointBehavior.next p true))
      (no : Represents code row.no (EndpointBehavior.next p false)) :
      Represents code (row.next pc (r.observation.control == .ok) r.value)
        (if r.observation.control = .ok then EndpointBehavior.next p r.value else p) := by
    by_cases ok : r.observation.control = .ok
    · cases r.value <;> simp [Row.next, ok, yes, no]
    · simpa [Row.next, ok] using rep
  cases rep with
  | pure h => exact ⟨_,EndpointTarget.fetch_some h,rfl,
      casesOn _ (.pure h) (.pure h)⟩
  | seq h rest => exact ⟨_,EndpointTarget.fetch_some h,rfl,
      casesOn _ rest rest⟩
  | receive h a b => exact ⟨_,EndpointTarget.fetch_some h,rfl,
      casesOn _ a b⟩

theorem same (rs : List Reply) (rep : Represents code pc p)
    (endAt : dispatch (table code) pc rs = some (dst,n)) (bill : Price) :
    meter bill (table code) pc rs = some (dst,direct bill p rs) := by
  induction rs generalizing pc n p with
  | nil =>
    cases Option.some.inj endAt
    rfl
  | cons r rs ih =>
    obtain ⟨row,read,tag,after⟩ := fetch rep r
    rw [dispatch, read] at endAt
    cases tail : dispatch (table code) (row.next pc (r.observation.control == .ok) r.value) rs with
    | none => simp [tail] at endAt
    | some x =>
      rcases x with ⟨last,k⟩
      simp [tail] at endAt
      obtain ⟨rfl, rfl⟩ := endAt
      rw [meter,read]
      simp [ih after tail,direct,tag]

def issued : Lifetime.Event → List Lifetime.Key
  | .admit k => [k]
  | _ => []

theorem inventory (run : Lifetime.Run loans l es final) :
    final.issued = (es.flatMap issued).reverse ++ l.issued := by
  induction run with
  | nil => rfl
  | cons step _ ih => cases step <;> simp [ih,issued,Lifetime.State.complete]

structure Tariff where
  poll : Price
  owner : Lifetime.Event → Nat
  key : Nat

def custody (t : Tariff) (es : List Event) (keys : List Lifetime.Key) :=
  ((es.flatMap Event.lifetimes).map t.owner).sum + keys.length * t.key

/-- Both sides keep the same complete inventory, including settled keys.
    The owner pays by physical event and by key retained at this cut.
    The driver pays by operation and reply, plus one row read per poll. -/
theorem cost (ready : Ready slots code pc s out) (run : BranchExecution.Run loans s es last) :
    ∃ dst host, Ready slots code dst last out ∧ replay loans (view s) es = some host ∧
      host = view last ∧
      host.ledger.issued = ((es.flatMap Event.lifetimes).flatMap issued).reverse ++
        s.lifetime.issued ∧
      dispatch (table code) pc (es.flatMap Event.replies) =
        some (dst,(es.flatMap Event.replies).length) ∧
      ∀ t : Tariff,
        (meter t.poll (table code) pc (es.flatMap Event.replies)).map
          (fun a => (a.1,a.2 + custody t es host.ledger.issued)) =
        some (dst, direct t.poll s.source.program (es.flatMap Event.replies) +
          custody t es last.lifetime.issued) := by
  obtain ⟨host, dst, drive, endReady⟩ := Installed.project ready run
  have executed := Installed.erase_guards drive
  refine ⟨dst,view last,endReady,host,rfl,inventory run.lifetime_run,executed,?_⟩
  intro t
  rw [same _ ready.2.2 executed]
  rfl

end Koto.Polling

namespace Koto.Role.ServiceChange

/-- The distance to completing the current reply, in successful polls. -/
def remaining (c : Contract) : Cursor → Nat
  | .reading _ xs => c.inputWidth - xs.length + c.replyWidth
  | .writing ys _ => ys.length

def Finishes (x : Cursor) (e : Event) (y : Cursor) : Prop :=
  e.observed.control = .ok ∧ ∃ b t, x = .writing [b] t ∧ y = .reading t []

theorem decreases (valid : x.valid c = true) (step : Permitted c x e y)
    (ok : e.observed.control = .ok) :
    Finishes x e y ∨ remaining c y < remaining c x := by
  have h := step.2
  rw [ite_eq_right (fun n => n ok)] at h
  cases x with
  | reading s xs =>
    right
    simp only at h
    split at h
    · subst y; simp only [remaining, List.length_append, List.length_cons, List.length_nil] at *; omega
    · obtain ⟨len,reply,t,rfl,width,_⟩ := h
      simp only [remaining,width,List.length_append,List.length_cons,List.length_nil] at *
      omega
  | writing ys t =>
    change y = drain ys t at h
    subst y
    cases ys with
    | nil => simp [Cursor.valid] at valid
    | cons b bs =>
      cases bs with
      | nil => exact .inl ⟨ok,b,t,rfl,rfl⟩
      | cons a rest => exact .inr (by simp [drain, remaining])

/-- Indices count accepted host reports, including noncommits. An
    implementation may change between reports at the same cursor. -/
structure Stream (c : Contract) where
  cursor : Nat → Cursor
  event : Nat → Event
  valid : ∀ i, (cursor i).valid c = true
  step : ∀ i, Permitted c (cursor i) (event i) (cursor (i+1))

namespace Stream
variable {c : Contract} (s : Stream c)

def Responsive (retries : Nat) :=
  ∀ i, ∃ j, i ≤ j ∧ j ≤ i + retries ∧ (s.event j).observed.control = .ok

def Finished (j : Nat) := Finishes (s.cursor j) (s.event j) (s.cursor (j+1))

private theorem first (i k : Nat) (ok : (s.event (i+k)).observed.control = .ok) :
    ∃ j, i ≤ j ∧ j ≤ i+k ∧ s.cursor j = s.cursor i ∧ (s.event j).observed.control = .ok := by
  induction k generalizing i with
  | zero => exact ⟨i,Nat.le_refl _,Nat.le_refl _,rfl,ok⟩
  | succ k ih =>
    by_cases now : (s.event i).observed.control = .ok
    · exact ⟨i,Nat.le_refl _,by omega,rfl,now⟩
    have wait : s.cursor (i+1) = s.cursor i := by
      have h := (s.step i).2
      rwa [ite_eq_left now] at h
    obtain ⟨j,lo,hi,eq,done⟩ := ih (i+1) (by rwa [show i+1+k = i+k.succ by omega])
    exact ⟨j,by omega,by omega,eq.trans wait,done⟩

theorem by_polls (host : s.Responsive retries) (i : Nat) :
    ∃ j, i ≤ j ∧ j+1 ≤ i + remaining c (s.cursor i) * (retries+1) ∧ s.Finished j := by
  obtain ⟨u,lo,hi,ok⟩ := host i
  obtain ⟨j,start,last,eq,yes⟩ := s.first i (u-i) (by rwa [Nat.add_sub_of_le lo])
  rcases decreases (s.valid j) (s.step j) yes with done | smaller
  · have pos : 1 ≤ remaining c (s.cursor i) := by
      obtain ⟨_,b,t,h,_⟩ := done
      rw [← eq, h]; exact Nat.le_refl _
    have := Nat.mul_le_mul_right (retries+1) pos
    rw [Nat.one_mul] at this
    exact ⟨j,start,by omega,done⟩
  · rw [eq] at smaller
    obtain ⟨k,next,le,done⟩ := by_polls host (j+1)
    have h := Nat.mul_le_mul_right (retries+1) smaller
    rw [Nat.succ_mul] at h
    exact ⟨k,by omega,by omega,done⟩
termination_by remaining c (s.cursor i)
decreasing_by rw [← eq]; exact smaller

theorem recurring (host : s.Responsive retries) (i : Nat) :
    ∃ j, i ≤ j ∧ j+1 ≤ i + (c.inputWidth+c.replyWidth) * (retries+1) ∧ s.Finished j := by
  obtain ⟨j,lo,hi,done⟩ := s.by_polls host i
  have bound : remaining c (s.cursor i) ≤ c.inputWidth+c.replyWidth := by
    have h := s.valid i
    cases cur : s.cursor i with
    | reading => simp only [remaining]; omega
    | writing => simp [cur, Cursor.valid] at h; simp only [remaining]; omega
  exact ⟨j,lo,Nat.le_trans hi (Nat.add_le_add_left (Nat.mul_le_mul_right _ bound) _),done⟩

/-- The host supplies service and peer response. Separately, the scheduler
    must keep making opportunities available. This counts elapsed ticks
    including the final poll, starting at any cut in an infinite run. -/
theorem deadline (host : s.Responsive retries) (clock : Nat → Nat)
    (schedule : ∀ i, clock i < clock (i+1) ∧ clock (i+1) ≤ clock i + gap) (i : Nat) :
    ∃ j, i ≤ j ∧ s.Finished j ∧
      clock (j+1) ≤ clock i + ((c.inputWidth+c.replyWidth) * (retries+1)) * gap := by
  obtain ⟨j,lo,hi,done⟩ := s.recurring host i
  have elapsed (k : Nat) : clock (i+k) ≤ clock i + k * gap := by
    induction k with
    | zero => simp
    | succ k ih =>
      have := (schedule (i+k)).2
      rw [Nat.succ_mul, ← Nat.add_assoc i k 1]
      omega
  have h := elapsed (j+1-i)
  rw [Nat.add_sub_of_le (by omega : i ≤ j+1)] at h
  exact ⟨j,lo,done,Nat.le_trans h (Nat.add_le_add_left (Nat.mul_le_mul_right gap (by omega)) _)⟩

end Stream
end Koto.Role.ServiceChange

namespace Koto.Role.ServiceChange.Stream

/-- Eventual response suffices for unbounded recurrence. It supplies
    neither a common retry budget nor a wall-clock deadline. -/
theorem infinite (s : Stream c)
    (host : ∀ i, ∃ j, i ≤ j ∧ (s.event j).observed.control = .ok) (i : Nat) :
    ∃ j, i ≤ j ∧ s.Finished j := by
  obtain ⟨u,lo,ok⟩ := host i
  obtain ⟨j,start,_,eq,yes⟩ := s.first i (u-i) (by rwa [Nat.add_sub_of_le lo])
  rcases decreases (s.valid j) (s.step j) yes with done | smaller
  · exact ⟨j,start,done⟩
  · obtain ⟨k,next,done⟩ := infinite s host (j+1)
    exact ⟨k,by omega,done⟩
termination_by remaining c (s.cursor i)
decreasing_by rw [← eq]; exact smaller

/-- Arbitrarily large reported progress can coexist with permanent
    logical suspension, even when the scheduler polls every tick. -/
def stalled : Stream ⟨0,1,1,[]⟩ where
  cursor _ := .reading [] []
  event i := ⟨Cursor.offer (.reading [] []),⟨i,.errMore⟩,false⟩
  valid _ := rfl
  step _ := ⟨rfl,rfl⟩

theorem no_response (i : Nat) : (stalled.event i).observed.progress = i ∧ ¬ stalled.Finished i :=
  ⟨rfl,fun h => by cases h.1⟩

end Koto.Role.ServiceChange.Stream
