import Proof.TransportLaws
import Proof.RoleFIFO

/-! A record may arrive before its predecessor. Only an endpoint commit
    consumes queue space. A logical occurrence keeps its directed route
    and place even when the transport makes another copy. -/
namespace Koto.Role.FIFO.Transport
open Link.Buffered
open Koto.Port.Transport (Packet Program State)
open Sequence (Observation)
abbrev Physical := Koto.Port.Transport.Event

/-- Occurrence names disambiguate equal payloads on the same route. -/
abbrev Names := Route → List Nat

def set (q : Names) (r : Route) (xs : List Nat) : Names :=
  fun i => if i = r then xs else q i

def packet (edge : Nat) (b : Bool) : Packet := ⟨edge,if b then 1 else 0⟩

inductive Match (p : Program) (s : State) : Names → Turn → Names → Prop where
  | send (pc : s.pc[a]? = some i)
      (line : (p[a]?.bind (·[i]?)) = some (.send (packet e bit)))
      (fresh : ∀ old ∈ s.copies, old.edge ≠ e) :
      Match p s q (.send a b (.bool bit)) (set q (a,b) (q (a,b) ++ [e]))
  | receive (pc : s.pc[b]? = some i)
      (line : (p[b]?.bind (·[i]?)) = some (.receive (packet e bit)))
      (first : q (a,b) = e :: rest) :
      Match p s q (.recv a b (.bool bit)) (set q (a,b) rest)

def slot : Turn → Slot
  | .send _ b _ => (true,b)
  | .recv a _ _ => (false,a)
  | .localAction i => (false,i)

variable {n : Nat}

def Routed (team : Fin n → Member) (s : State) (e : Turn) : Prop :=
  e.legal n = true ∧ ∀ i : Fin n, i.val = e.actor →
    ∃ k, s.pc[i.val]? = some k ∧
      (team i).slots[k % (team i).slots.length]? = some (slot e)

def Follows (team : Fin n → Member) (pc next : Fin n → Nat) (e : Turn) : Prop :=
  ∀ i : Fin n, if i.val = e.actor then
    target (team i).code (signal e.port).1 (pc i) = some ((signal e.port).2,next i)
  else next i = pc i

structure Cut (n : Nat) where
  wire : State
  positions : Fin n → Nat
  queue : Queues
  names : Names

/-- The adapter log retains progress for noncommitting polls. A one-shot
    poll cannot absorb a multishot tail. Provider events cannot stand in
    for a commit. -/
inductive Event where
  | provider (e : Physical)
  | wait (actor : Nat) (reply : Observation)
  | commit (e : Turn) (progress : Nat)

def physical : Event → Option Physical
  | .provider e => some e
  | .wait .. => none
  | .commit e _ => some (.call e.actor)

def logical : Event → Option Turn
  | .commit e _ => some e
  | _ => none

def observed : Event → Option (Nat × Observation)
  | .wait i r => some (i,r)
  | .commit e bytes => some (e.actor,⟨bytes,.ok⟩)
  | _ => none

inductive Run (cap : Capacity) (team : Fin n → Member) (p : Program) :
    Cut n → List Event → Cut n → Prop where
  | stop : Run cap team p a [] a
  | provide (hidden : Koto.Port.Transport.observe e = none)
      (wire : Koto.Port.Transport.step p a.wire e = some next)
      (tail : Run cap team p {a with wire := next} es b) :
      Run cap team p a (.provider e :: es) b
  | wait (i : Fin n) (bytes : Nat)
      (tail : Run cap team p a es b) :
      Run cap team p a (.wait i.val ⟨bytes,.wouldBlock⟩ :: es) b
  | fail (i : Fin n) (bytes code : Nat) :
      Run cap team p a [.wait i.val ⟨bytes,.fail code⟩] a
  | commit (selected : Routed team a.wire e)
      (matched : Match p a.wire a.names e d.names)
      (wire : Koto.Port.Transport.step p a.wire (.call e.actor) = some d.wire)
      (queue : drive cap a.queue e = some d.queue)
      (moves : Follows team a.positions d.positions e)
      (progress : Nat) (tail : Run cap team p d es b) :
      Run cap team p a (.commit e progress :: es) b

variable {p : Program} {cap : Capacity} {team : Fin n → Member} {a b : Cut n} {es : List Event}

theorem no_tail (h : Run cap team p a es b) :
    ∀ o ∈ es.filterMap observed, o.2.control ≠ .errMore := by
  induction h with
  | stop => simp
  | provide _ _ _ ih => exact ih
  | wait _ _ _ ih | commit _ _ _ _ _ _ _ ih =>
    intro o found
    simp only [List.filterMap_cons,observed,List.mem_cons] at found
    rcases found with rfl | prev
    · intro h; cases h
    · exact ih _ prev
  | fail => simp [observed]

theorem heads {out : Names} (paired : Match p a.wire a.names (.recv i j (.bool bit)) out)
    (wire : Koto.Port.Transport.step p a.wire (.call j) = some b.wire) :
    ∃ e rest, a.names (i,j) = e :: rest ∧ out (i,j) = rest ∧
      packet e bit ∈ a.wire.seen ∧ e ∉ a.wire.consumed ∧
      b.wire.consumed = e :: a.wire.consumed := by
  cases paired with
  | receive pc line first =>
    exact ⟨_,_,first,by simp [set],Koto.Port.Transport.receive pc line wire⟩

theorem replay (h : Run cap team p a es b) :
    Koto.Port.Transport.run p a.wire (es.filterMap physical) = some b.wire ∧
    (es.filterMap physical).filterMap Koto.Port.Transport.observe =
      (es.filterMap logical).map Turn.actor ∧
    drain cap a.queue (es.filterMap logical) = some b.queue ∧
    ∀ i : Fin n, let word := project i (es.filterMap logical)
      Role.run (target (team i).code) (a.positions i) (word.map Prod.fst) =
        some (word.map Prod.snd,b.positions i) := by
  induction h with
  | stop | fail => exact ⟨rfl,rfl,rfl,fun _ => rfl⟩
  | wait _ _ _ ih => exact ih
  | provide hidden wire _ ih =>
    refine ⟨?_,?_,ih.2.2⟩
    · simp only [List.filterMap_cons,physical,Koto.Port.Transport.run,wire,Option.bind_some]
      exact ih.1
    · simp only [List.filterMap_cons,physical,hidden,ih.2.1]
      rfl
  | @commit a e d es b selected matched wire queue moves count _ ih =>
    refine ⟨?_,?_,?_,?_⟩
    · simp [physical,Koto.Port.Transport.run,wire,ih.1]
    · simp [physical,logical,Koto.Port.Transport.observe,ih.2.1]
    · simp [logical,drain,queue,ih.2.2.1]
    intro i
    have rest := ih.2.2.2 i
    simp only [project,localWord] at rest
    specialize moves i
    split at moves <;> rename_i eq
    · simp only [eq,List.map_map] at rest
      simp [logical,project,localWord,Turn.view,eq,Role.run,moves,rest]
    · rw [moves] at rest
      simpa [logical,project,localWord,Turn.view,eq] using rest

theorem free (h : Run cap team p a es b) (fits : ∀ r, (a.queue r).length ≤ cap r) :
    ∀ r, (b.queue r).length ≤ cap r := by
  induction h with
  | stop | fail => exact fits
  | provide _ _ _ ih | wait _ _ _ ih => exact ih fits
  | commit _ _ _ queue _ _ _ ih =>
    apply ih
    intro r
    have h := (drive_iff.mp queue) r
    specialize fits r
    unfold serve at h
    split at h
    · exact (Option.some.inj h) ▸ fits
    · split at h
      · rw [← Option.some.inj h,List.length_append,List.length_singleton]; omega
      · contradiction
    · split at h
      · contradiction
      · split at h
        · rw [← Option.some.inj h]; simp_all only [List.length_cons]; omega
        · contradiction

theorem Match.bit (h : Match p s q e r) : isBit e = true := by cases h <;> rfl

theorem composition (h : Run cap team p a es b) (unique : a.wire.consumed.Nodup)
    (fits : ∀ r, (a.queue r).length ≤ cap r) :
    Trace cap team a.queue a.positions (es.filterMap logical) ∧
    b.wire.consumed.Nodup ∧
    b.wire.pc = ((es.filterMap logical).map Turn.actor).foldl Koto.Port.Transport.direct a.wire.pc ∧
    ∀ r, (b.queue r).length + (cap r - (b.queue r).length) = cap r := by
  obtain ⟨raw,same,queues,roles⟩ := replay h
  have sim := Koto.Port.Transport.simulation raw
  have projectPC := sim.1
  unfold Koto.Port.Transport.projects at projectPC
  rw [same] at projectPC
  refine ⟨⟨?_,?_,by rw [queues]; rfl,fun i => ⟨_,roles i⟩⟩,sim.2 unique,projectPC.symm,
    fun r => Nat.add_sub_of_le (free h fits r)⟩
  · clear raw same queues roles sim projectPC unique fits
    induction h with
    | stop | fail => rfl
    | provide _ _ _ ih | wait _ _ _ ih => exact ih
    | commit selected _ _ _ _ _ _ ih => simp [logical,selected.1,ih]
  · clear raw same queues roles sim projectPC unique fits
    induction h with
    | stop | fail => rfl
    | provide _ _ _ ih | wait _ _ _ ih => exact ih
    | commit _ paired _ _ _ _ _ ih => simp [logical,paired.bit,ih]

end Koto.Role.FIFO.Transport
