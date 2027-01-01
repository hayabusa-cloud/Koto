import Proof.RoleCut
import Proof.RoleRecording
import Proof.Wiring

/-! Reconstruct the installed addresses and the remaining host obligations
    from independent recordings at one common logical cut. -/
namespace Koto.Role.Cut
open Link (Port ports)
open Link.Buffered (Turn localWord empty drain)
open Koto.Role.Execution (history wire)

def routes (word : List FIFO.Slot) (count : Nat) : List FIFO.Slot :=
  (List.range count).map fun i => word[i % word.length]?.getD (false,0)

private def beforeCleanup : BranchExecution.Event → Bool
  | .poll .close _ | .poll (.release _) _ => false
  | _ => true

private def cleanupOnly : BranchExecution.Event → Bool
  | .host _ | .poll .close _ | .poll (.release _) _ => true
  | _ => false

private theorem split {α β : Type} {f : α → List β → Option α}
    (one : ∀ x e es, f x (e :: es) = (f x [e]).bind (fun t => f t es))
    (nil : ∀ x, f x [] = some x) (xs ys : List β) {x y}
    (run : f x (xs ++ ys) = some y) : ∃ t, f x xs = some t ∧ f t ys = some y := by
  induction xs generalizing x with
  | nil => exact ⟨x,nil x,run⟩
  | cons e es ih =>
    rw [List.cons_append,one] at run
    obtain ⟨t,h,rest⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨u,left,right⟩ := ih rest
    exact ⟨u,by rw [one,h]; exact left,right⟩

/-- A sample has two projections. The address and ledger come from all
    events. Its messages retain only the successful transfers. -/
structure Sample where
  member : FIFO.Member
  slots : Installed.Slots
  loans : Lifetime.Loans
  events : List BranchExecution.Event
  pc : Nat
  host : Installed.Host
  bits : List Bit
  checked : check member.spec member.code member.entries = true
  directions : member.slots.map Prod.fst = member.spec.word
  schema : Installed.fits slots member.spec.owned
  driver : Installed.drive (EndpointTarget.table member.code) slots 0 events = some pc
  owner : Installed.replay loans (Execution.initial member.spec) events = some host
  routed : bits.map (fun m => (m.send,m.peer)) = routes member.slots bits.length
  projected : history (events.takeWhile beforeCleanup) = wire (bits.map (FIFO.signal ∘ Bit.port))
  cleanup : (events.dropWhile beforeCleanup).all cleanupOnly = true

/-- A joint history reaches the checked program address after exactly
    the projected transfers. No extra poll represents a turn boundary. -/
def Reaches (s : Sample) (ps : List Port) : Prop :=
  Execution.Result s.member.spec s.member.code s.member.entries s.slots s.loans
    s.events s.pc s.host ∧
  ∃ pc owner,
    run (target s.member.code) 0 ((ps.map FIFO.signal).map Prod.fst) =
      some ((ps.map FIFO.signal).map Prod.snd,pc) ∧
    ps.length = (history (s.events.takeWhile beforeCleanup)).length ∧
    Execution.Result s.member.spec s.member.code s.member.entries s.slots s.loans
      (s.events.takeWhile beforeCleanup) pc owner ∧
    Installed.drive (EndpointTarget.table s.member.code) s.slots pc
      (s.events.dropWhile beforeCleanup) = some s.pc ∧
    Installed.replay s.loans owner (s.events.dropWhile beforeCleanup) = some s.host

theorem Sample.reaches (s : Sample) : Reaches s (s.bits.map Bit.port) := by
  let front := s.events.takeWhile beforeCleanup
  let tail := s.events.dropWhile beforeCleanup
  have eq : history front = wire ((s.bits.map Bit.port).map FIFO.signal) := by
    rw [List.map_map]; exact s.projected
  have both : front ++ tail = s.events := List.takeWhile_append_dropWhile
  obtain ⟨pc,left,right⟩ := split (f := Installed.drive (EndpointTarget.table s.member.code) s.slots)
    (by intros; simp [Installed.drive]) (fun _ => rfl) front tail (both.symm ▸ s.driver)
  obtain ⟨owner,early,later⟩ := split (f := Installed.replay s.loans)
    (by intros; simp [Installed.replay]) (fun _ => rfl) front tail (both.symm ▸ s.owner)
  refine ⟨Execution.soundness s.checked s.schema s.driver s.owner,pc,owner,
    Execution.replay_committed _ left eq,?_,Execution.soundness s.checked s.schema left early,
    right,later⟩
  change (s.bits.map Bit.port).length = (history front).length
  rw [eq]
  induction s.bits with
  | nil => rfl
  | cons m ms ih =>
    change _ + 1 = _ + 1
    exact congrArg Nat.succ ih

variable {n : Nat} {logs : Fin n → Sample}
def words (logs : Fin n → Sample) : Words n := fun i => (logs i).bits

theorem joint_rendezvous (ok : Rendezvous (words logs)) :
    ∃ w : List Link.Event, w.all (Link.Event.legal n) = true ∧
      ∀ i : Fin n, ports i w = ((logs i).bits.map Bit.port) ∧ Reaches (logs i) (ports i w) := by
  obtain ⟨w,legal,eq⟩ := ok
  exact ⟨w,legal,fun i => ⟨eq i,by rw [eq i]; exact (logs i).reaches⟩⟩

private theorem bit_of_port {e : Turn} {m : Bit} (h : e.port = m.port) :
    FIFO.isBit e = true := by
  rcases m with ⟨_ | _,j,b⟩ <;> cases e <;> simp [Turn.port,Bit.port] at h <;>
    obtain ⟨_,rfl⟩ := h <;> rfl

/-- The existential network execution contains the actual bits, the
    precise remaining queues and every locally recovered continuation. -/
theorem joint_fifo {k} (ok : Buffered (words logs) k) :
    ∃ w q, FIFO.Trace (fun _ => k) (fun i => (logs i).member) empty (fun _ => 0) w ∧
      drain (fun _ => k) empty w = some q ∧
      (∀ i : Fin n, localWord i w = (logs i).bits.map Bit.port ∧ Reaches (logs i) (localWord i w)) ∧
      ∀ a b : Fin n, q (a,b) = outstanding (words logs) a b := by
  obtain ⟨w,q,legal,wire,eq⟩ := ok
  have localRuns (i : Fin n) : Reaches (logs i) (localWord i w) := by
    rw [eq i]; exact (logs i).reaches
  refine ⟨w,q,⟨legal,?_,by rw [wire]; rfl,fun i => ⟨_,(localRuns i).2.choose_spec.choose_spec.1⟩⟩,wire,
    fun i => ⟨eq i,localRuns i⟩,queue wire eq⟩
  apply List.all_eq_true.mpr
  intro e mem
  let i : Fin n := ⟨e.actor,e.actor_lt (List.all_eq_true.mp legal e mem)⟩
  have seen : e.port ∈ localWord i w :=
    List.mem_filterMap.mpr ⟨e,mem,by simp [Turn.view,i]⟩
  rw [eq i] at seen
  obtain ⟨m,_,h⟩ := List.mem_map.mp seen
  exact bit_of_port h.symm

/-- The source checker supplies a nominal message and its width. -/
abbrev Message := Wiring.Slot String × Nat

structure Input where
  name : String
  messages : List Message
  sample : Sample
  witness : ByteArray
  image : Bool
  recording : ByteArray
  resources : List String
  limit : Option Nat
  physical : Option (List CompletionBatch.Capture.Input)
  frame : Option Recording.FrameSlot
  busy : Option LoanInference.Samples

def Input.layout (x : Input) (i n : Nat) : Bool :=
  x.messages.zipIdx.all (fun ((s,w),j) =>
    s.role == i && s.action == j && 0 < w && s.peer < n && s.peer != i &&
    s.hint.all (· == s.peer)) &&
  x.messages.flatMap (fun (s,w) => List.replicate w (s.sending,s.peer)) ==
    x.sample.member.slots

def Input.route (x : Input) (sending : Bool) (peer : Nat) : List (String × Nat) :=
  x.messages.filterMap fun (s,w) =>
    if s.sending == sending && s.peer == peer then some (s.payload,w) else none

/-- Compare the whole declared turn even when the recording stops partway
    through a message, or before either side uses a route. -/
def wired (files : Vector Input n) : Bool :=
  (List.finRange n).all fun i =>
    files[i].layout i n && (List.finRange n).all fun j =>
      files[i].route true j == files[j].route false i

private def document (file : String) (bytes : ByteArray) (format : String) : IO Lean.Json := do
  let data ← IO.FS.readBinFile file
  unless data == bytes do throw <| IO.userError s!"input differs at {file}"
  let some text := String.fromUTF8? data | throw <| IO.userError "invalid UTF-8"
  -- The trace index contains a map keyed by participant name.
  let root ← IO.ofExcept ((ReplayJSON.parse text).bind ReplayJSON.record)
  unless (← IO.ofExcept (root.getObjValAs? String "format")) == format do
    throw <| IO.userError s!"expected {format}"
  return root

private def binding (names : List String) (input : Input) (row : Lean.Json) :
    Except String String := do
  let row ← ReplayJSON.record row
  unless (← row.getObjValAs? String "name") == input.name do throw "role order differs"
  let peers : Option (List (Option String)) ← Lean.fromJson? (row.getObjValD "peers")
  let hints := peers.getD (List.replicate input.messages.length none)
  unless hints.length == input.messages.length do throw "peer count differs"
  for hint in hints, (slot,_) in input.messages do
    let declared ← slot.hint.mapM fun i => do
      let some peer := names[i]? | throw "unknown peer"
      pure peer
    unless declared == hint do throw s!"peer declaration differs at {input.name}"
  row.getObjValAs? String "source"

def replay (manifest calls : ByteArray) (inputs : List Input) (args : List String) : IO Unit := do
  let [file,index] := args | throw <| IO.userError "expected a manifest and a trace index"
  let network ← document file manifest "koto/link/1"
  let logs ← document index calls "koto/role-calls/1"
  let rows ← IO.ofExcept (network.getObjValAs? (List Lean.Json) "roles")
  let traces ← IO.ofExcept (logs.getObjVal? "traces")
  let names := inputs.map Input.name
  unless rows.length == inputs.length && (← IO.ofExcept traces.getObj?).size == inputs.length &&
      !inputs.isEmpty && decide names.Nodup do throw <| IO.userError "roster differs"
  unless wired inputs.toArray.toVector do throw <| IO.userError "inconsistent message routes"
  for row in rows, input in inputs do
    let source ← IO.ofExcept (binding names input row)
    let path ← IO.ofExcept (traces.getObjValAs? String input.name)
    let s := input.sample
    Recording.replay input.witness s.member.code input.image input.recording s.member.spec
      input.resources s.loans s.events input.limit input.physical
      [(ReplayJSON.inputPath file source).toString,(ReplayJSON.inputPath index path).toString]
      input.frame input.busy

end Koto.Role.Cut
