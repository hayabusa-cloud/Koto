import Proof.RecurringTransport
import Proof.ServiceInstallation

/-! A link can use a role with a different private encoding at each
    installation. Its observations include the progress of failed polls. -/
namespace Koto.Role.FIFO.Transport
open Link.Buffered
open ServiceChange (Cursor History Permitted)
open ServiceChange.Live (Path event)
open PhysicalOwner (Inventory)
open Sequence (Observation)

variable {n : Nat} {cap : Capacity} {team : Fin n → Member} {p : Koto.Port.Transport.Program}
    {a b : Cut n} {es : List Event}

/-- Count the remaining slots from occurrence identities alone. Two equal
    queued bits still require two positions. -/
theorem balance (h : Run cap team p a es b)
    (counts : ∀ r, (a.names r).length = (a.queue r).length) :
    ∀ r, (b.names r).length = (b.queue r).length := by
  induction h with
  | stop | fail => exact counts
  | provide _ _ _ ih | wait _ _ _ ih => exact ih counts
  | @commit e d _ _ a _ matched _ queue _ _ _ ih =>
    apply ih
    intro r
    have q := (drive_iff.mp queue) r
    specialize counts r
    generalize a.names = ns at matched counts
    generalize d.names = ds at matched ⊢
    cases matched with
    | @send i _ _ _ j _ _ _ _ =>
      by_cases eq : r = (i,j)
      · subst r
        simp [Turn.operation,Turn.request,serve] at q
        simp [set,← q.2,counts]
      · simp [Turn.operation,Turn.request,serve,Ne.symm eq] at q
        simp [set,eq,counts,q]
    | @receive j _ _ _ _ i _ _ _ first =>
      by_cases eq : r = (i,j)
      · subst r
        rw [first,List.length_cons] at counts
        simp [Turn.operation,Turn.request,serve] at q
        split at q
        · contradiction
        · split at q
          · simp [set,← Option.some.inj q]
            simp_all only [List.length_cons]
            omega
          · contradiction
      · simp [Turn.operation,Turn.request,serve,Ne.symm eq] at q
        simp [set,eq,counts,q]

/-- At a blocked or failed attempt there is no wire turn. Keep the entire
    progress/control pair. At a commit also demand the exact poll and offer. -/
abbrev View := Observation × Option (Poll × Nat)

def read (i : Nat) : Event → Option View
  | .provider _ => none
  | .wait j observation => if i = j then some (observation,none) else none
  | .commit turn bytes =>
      if i = turn.actor then some (⟨bytes,.ok⟩,some (signal turn.port)) else none

def view (e : ServiceChange.Event) : View :=
  (e.observed,if e.observed.control = .ok then some (e.poll,e.offer) else none)

theorem committed (i : Nat) (es : List Event) :
    (es.filterMap (read i)).filterMap Prod.snd = project i (es.filterMap logical) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    cases e with
    | provider => exact ih
    | wait j o =>
      by_cases h : i = j
      · subst j; simp [read]; exact ih
      · simp [read,h]; exact ih
    | commit t bytes =>
      simp only [project,localWord] at *
      by_cases h : i = t.actor
      · subst i; simp [read,logical,Turn.view,ih]
      · simp [read,h,logical,Turn.view,ih]

/-- A role contract on the committed port word. An implementation can
    change its program counters and data representation between letters. -/
inductive Allowed (c : Contract) : Cursor → List (Poll × Nat) → Cursor → Prop where
  | stop : Allowed c x [] x
  | step {e : ServiceChange.Event} (commits : e.observed.control = .ok)
      (law : Permitted c x e y) (tail : Allowed c y more z) :
      Allowed c x ((e.poll,e.offer) :: more) z

theorem erase {H : Type} {l r : H} {host : H → ServiceChange.Event → H → Prop}
    (h : History host c x l word y r) :
    Allowed c x ((word.map view).filterMap Prod.snd) y := by
  induction h with
  | stop => exact .stop
  | @poll x e y _ _ _ _ _ law _ _ ih =>
    by_cases ok : e.observed.control = .ok
    · simpa [view,ok] using Allowed.step ok law ih
    · have same : y = x := by simpa [ok] using law.2
      subst y
      simpa [view,ok] using ih

/-- Join the surviving I/O owner to the selected member by its observed
    calls. The linked word must obey that member's application laws, even
    when the implementation changes between receive and reply. -/
theorem linked (run : Run cap team p a es b) (i : Fin n)
    (path : Path c initial loans slots seat s inputs dst t)
    (ready : ServiceChange.Live.Ready c initial seat x) (inv : Inventory rs s)
    (same : ((Independent.actions inputs).map event).map view = es.filterMap (read i)) :
    (∃ y, ServiceChange.Live.Ready c initial dst y ∧ Allowed c x (project i (es.filterMap logical)) y) ∧
    Inventory rs t ∧ (PhysicalOwner.admissions inputs).Nodup ∧
    ∀ j : Fin n, Role.run (target (team j).code) (a.positions j)
      ((project j (es.filterMap logical)).map Prod.fst) =
      some ((project j (es.filterMap logical)).map Prod.snd,b.positions j) := by
  obtain ⟨⟨y,final,h⟩,_,valid,once,_⟩ := ServiceChange.Live.sound path ready inv
  have legal := erase h
  rw [same, committed] at legal
  exact ⟨⟨y,final,legal⟩,valid,once,(replay run).2.2.2⟩

/-- The terminal part of a connection can still drop pending packets and
    return loans. The two ledgers may drain in either order. -/
inductive End where
  | drop (copy : Nat)
  | settle (copy : Nat)

def End.action : End → Physical
  | .drop i => .drop i
  | .settle i => .settle i

def End.loan : End → Option Nat
  | .drop _ => none
  | .settle i => some i

def End.packet : End → Option Nat
  | .drop i => some i
  | .settle _ => none

open Koto.Port.Transport (State held)

private theorem account {s t : State} {events : List End}
    (done : Koto.Port.Transport.run p s (events.map End.action) = some t) :
    (events.filterMap End.loan).Nodup ∧ (events.filterMap End.packet).Nodup ∧
    (∀ i, held t i ↔ held s i ∧ i ∉ events.filterMap End.loan) ∧
    (∀ i, i ∈ t.pending ↔ i ∈ s.pending ∧ i ∉ events.filterMap End.packet) ∧
    (∀ i ∈ events.filterMap End.loan, held s i) ∧
    (∀ i ∈ events.filterMap End.packet, i ∈ s.pending) := by
  induction events generalizing s with
  | nil =>
    cases done
    simp
  | cons e rest ih =>
    obtain ⟨u,h,next⟩ := Option.bind_eq_some_iff.mp done
    obtain ⟨ls,ds,live,pending,returned,dropped⟩ := ih next
    cases e with
    | drop j =>
      simp [End.action,Koto.Port.Transport.step] at h
      obtain ⟨old,rfl⟩ := h
      simp only [List.mem_filter,bne_iff_ne] at pending dropped
      have fresh : j ∉ rest.filterMap End.packet := fun h => (dropped j h).2 rfl
      simp only [List.filterMap_cons,End.loan,End.packet]
      refine ⟨ls,List.nodup_cons.mpr ⟨fresh,ds⟩,live,?_,returned,?_⟩
      · intro i; rw [pending,List.mem_cons]; simp only [not_or, and_assoc]
      · intro i hi
        rcases List.mem_cons.mp hi with rfl | h
        · exact old
        · exact (dropped i h).1
    | settle j =>
      simp [End.action,Koto.Port.Transport.step] at h
      obtain ⟨old,rfl⟩ := h
      have cut (i : Nat) :
          held {s with loans := s.loans.filter (·.1 != j)} i ↔ held s i ∧ i ≠ j := by
        simp only [held,List.mem_map,List.mem_filter,bne_iff_ne]
        constructor
        · rintro ⟨d,⟨hd,ne⟩,rfl⟩; exact ⟨⟨d,hd,rfl⟩,ne⟩
        · rintro ⟨⟨d,hd,rfl⟩,ne⟩; exact ⟨d,⟨hd,ne⟩,rfl⟩
      have fresh : j ∉ rest.filterMap End.loan := fun h => ((cut j).mp (returned j h)).2 rfl
      simp only [List.filterMap_cons,End.loan,End.packet]
      refine ⟨List.nodup_cons.mpr ⟨fresh,ls⟩,ds,?_,pending,?_,dropped⟩
      · intro i; rw [live,cut,List.mem_cons]; simp only [not_or, and_assoc]
      · intro i hi
        rcases List.mem_cons.mp hi with rfl | h
        · simpa [held] using old
        · exact ((cut i).mp (returned i h)).1

/-- After a normal stop or a failed call, closing the provider is exact
    when each outstanding packet and each outstanding loan is accounted
    for once. The close cannot change any committed endpoint position. -/
theorem close (h : Run cap team p a es b) {events : List End} {t : State}
    (done : Koto.Port.Transport.run p b.wire (events.map End.action) = some t) :
    Koto.Port.Transport.run p a.wire (es.filterMap physical ++ events.map End.action) = some t ∧
    t.pc = b.wire.pc ∧ (events.filterMap End.loan).Nodup ∧ (events.filterMap End.packet).Nodup ∧
    ((t.loans = [] ∧ t.pending = []) ↔
      (∀ i, held b.wire i ↔ i ∈ events.filterMap End.loan) ∧
      (∀ i, i ∈ b.wire.pending ↔ i ∈ events.filterMap End.packet)) := by
  have same := (Koto.Port.Transport.simulation done).1
  have hidden : (events.map End.action).filterMap Koto.Port.Transport.observe = [] := by
    clear done same
    induction events with
    | nil => rfl
    | cons e _ ih => cases e <;> exact ih
  simp [Koto.Port.Transport.projects,hidden] at same
  obtain ⟨ls,ds,live,pending,returned,dropped⟩ := account done
  refine ⟨by rw [Koto.Port.Transport.append,(replay h).1]; exact done,same.symm,ls,ds,?_⟩
  constructor
  · rintro ⟨noneL,noneP⟩
    constructor
    · exact fun i => ⟨fun hi => by
        apply Classical.byContradiction
        intro hn
        have bad := (live i).mpr ⟨hi,hn⟩
        simp [held,noneL] at bad, returned i⟩
    · exact fun i => ⟨fun hi => by
        apply Classical.byContradiction
        intro hn
        have bad := (pending i).mpr ⟨hi,hn⟩
        simp [noneP] at bad, dropped i⟩
  · rintro ⟨allL,allP⟩
    constructor
    · apply List.eq_nil_iff_forall_not_mem.mpr
      intro d hd
      obtain ⟨old,missed⟩ := (live d.1).mp (List.mem_map.mpr ⟨d,hd,rfl⟩)
      exact missed ((allL _).mp old)
    · exact List.eq_nil_iff_forall_not_mem.mpr fun i hi => by
        obtain ⟨old,missed⟩ := (pending i).mp hi
        exact missed ((allP _).mp old)

end Koto.Role.FIFO.Transport
