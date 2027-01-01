import Proof.EndpointText
import Proof.EndpointWasm

/-! Run the two exported operations, keeping one installed driver for
    the entire reply sequence. Costs count source array reads or Wasm
    loads. The host supplies the poll results and keeps the resources. -/
namespace Koto.EndpointDriver
open EndpointABI EndpointRender EndpointTarget Branch

def storage (ext : String) := if ext == "wasm" then Storage.wasm else Storage.array

def install (ext : String) (n : Nat) (bytes : ByteArray) : Option Driver :=
  if ext == "wasm" then (EndpointWasm.decode bytes).map EndpointWasm.Instance.call
  else EndpointText.decode ext n bytes

theorem installed {code : Code} (made : render ext code = .ok bytes) :
    ∃ d, install ext code.length bytes = some d ∧ Implements (storage ext) (table code) d := by
  have length : code.length = (table code).length := by simp [table]
  unfold render at made
  dsimp only at made
  split at made
  · rename_i fit
    split at made
    · rename_i wasm
      cases made
      obtain ⟨m,read,h⟩ := EndpointWasm.correct fit
      exact ⟨m.call,by rw [install,ite_eq_left wasm,read]; rfl,by rw [storage,ite_eq_left wasm]; exact h⟩
    · rename_i text
      split at made
      · rename_i t found
        cases made
        rw [install,ite_eq_right text,storage,ite_eq_right text,length]
        exact EndpointText.correct found fit
      · contradiction
  · contradiction

/-- One offer, then one next call. A return or invalid counter cannot
    consume an additional reply. -/
def poll (d : Driver) (pc : Nat) (q : Reply) : Option (Nat × Nat) := do
  let (tag,first) ← d pc .offer
  guard (3 ≤ tag ∧ tag ≠ invalid)
  let (dst,second) ← d pc (.next (q.observation.control == .ok).toNat q.value.toNat)
  return (dst,first.length + second.length)

def drive (d : Driver) (pc : Nat) : List Reply → Option (Nat × Nat)
  | [] => some (pc,0)
  | q :: qs => do
    let (next,k) ← poll d pc q
    let (last,rest) ← drive d next qs
    return (last,k + rest)

/-- A successful exchange reads an offer and, on commitment, one
    successor. Each Wasm call also loads the count at address zero. -/
def charge (s : Storage) (q : Reply) :=
  2*s.header.length + 1 + (q.observation.control == .ok).toNat

private theorem poll_eq {rs : List Row} (fit : fits rs = true) (h : Implements s rs d)
    (pc : Nat) (q : Reply) :
    poll d pc q = (EndpointMemory.advance rs pc q).map (·,charge s q) := by
  cases eq : rs[pc]? with
  | none =>
    rw [poll,h.miss eq,EndpointMemory.advance,eq]
    rfl
  | some r =>
    rw [poll,h,h,EndpointMemory.advance]
    have bound := (table_bounds fit).2.2 _ (List.mem_of_getElem? eq)
    have valid : r.offer ≠ invalid := by unfold invalid; omega
    by_cases active : 3 ≤ r.offer
    · cases s <;> cases ok : q.observation.control == .ok <;> cases q.value <;>
        simp [spec,eq,answer,active,valid,reads,charge,ok,guard,Storage.header]
    · simp only [spec,eq,answer,Option.bind_eq_bind,Option.bind_some,guard,
        ite_eq_right active,ite_eq_right (fun x : 3 ≤ r.offer ∧ r.offer ≠ invalid => active x.1)]
      rfl

theorem drive_eq {rs : List Row} (fit : fits rs = true) (h : Implements s rs d)
    (pc : Nat) (qs : List Reply) :
    drive d pc qs = (EndpointMemory.drive rs pc qs).map (·,(qs.map (charge s)).sum) := by
  induction qs generalizing pc with
  | nil => rfl
  | cons q qs ih =>
    rw [drive,poll_eq fit h,EndpointMemory.drive]
    cases step : EndpointMemory.advance rs pc q with
    | none => rfl
    | some dst =>
      simp only [Option.bind_eq_bind,Option.map_some,Option.bind_some,ih,List.map_cons,List.sum_cons]
      cases EndpointMemory.drive rs dst qs <;> rfl

def run (ext : String) (n : Nat) (bytes : ByteArray) (qs : List Reply) :=
  (install ext n bytes).bind fun d => drive d 0 qs

theorem exact {code : Code} (made : render ext code = .ok bytes) (qs : List Reply) :
    run ext code.length bytes qs = (EndpointMemory.execute ext code.length bytes qs).map
      (·,(qs.map (charge (storage ext))).sum) := by
  obtain ⟨d,load,h⟩ := installed made
  obtain ⟨fit,read⟩ := EndpointMemory.recover_render made
  rw [run,load,EndpointMemory.execute,read]
  exact drive_eq fit h 0 qs

theorem execution {code : Code} (made : render ext code = .ok bytes)
    (ok : check p state = some out) (image : matchCode code 0 p = true) (qs : List Reply) :
    (∀ dst cost, run ext code.length bytes qs = some (dst,cost) →
      cost = (qs.map (charge (storage ext))).sum ∧
      ∃ c, Run ⟨p,state⟩ qs c ∧ Represents code dst c.program ∧ c.state.WF ∧ Typed c.program c.state out) ∧
    (∀ c, Run ⟨p,state⟩ qs c → ∃ dst, run ext code.length bytes qs =
      some (dst,(qs.map (charge (storage ext))).sum) ∧ Represents code dst c.program) := by
  obtain ⟨forward,back⟩ := EndpointMemory.execution made ok image qs
  rw [exact made]
  constructor
  · intro dst cost reached
    obtain ⟨i,ran,e⟩ := Option.map_eq_some_iff.mp reached
    cases e
    exact ⟨rfl,forward _ ran⟩
  · intro c r
    obtain ⟨i,ran,rep⟩ := back c r
    exact ⟨i,by rw [ran]; rfl,rep⟩

/-- The last offer is read separately, without polling. -/
def observe (ext : String) (n : Nat) (bytes : ByteArray) (qs : List Reply) :
    Option (Nat × Nat) := do
  let d ← install ext n bytes
  let (pc,k) ← drive d 0 qs
  let (tag,addresses) ← d pc .offer
  return (tag,k + addresses.length)

theorem surface_return {code : Code} (made : render ext code = .ok bytes)
    (specialized : Surface.specialize src env = some p)
    (ok : check p state = some out) (image : matchCode code 0 p = true)
    (observed : observe ext code.length bytes qs = some (valueTag v,k)) :
    k = (qs.map (charge (storage ext))).sum + ((storage ext).header.length + 1) ∧
    v.type = out.type ∧ ∃ rest localEnv,
      Surface.Run ⟨src,env,state⟩ qs ⟨rest,localEnv,out.state⟩ ∧ Surface.Returns rest localEnv v := by
  obtain ⟨d,load,h⟩ := installed made
  obtain ⟨fit,read⟩ := EndpointMemory.recover_render made
  rw [observe,load] at observed
  simp only [Option.bind_eq_bind,Option.bind_some,drive_eq fit h] at observed
  cases ran : EndpointMemory.drive (table code) 0 qs with
  | none => rw [ran] at observed; contradiction
  | some pc =>
    rw [ran] at observed
    simp only [Option.map_some,Option.bind_some] at observed
    rw [h pc .offer,spec] at observed
    cases row : (table code)[pc]? with
    | none =>
      have bad : invalid ≠ valueTag v := by
        cases v with
        | unit => decide
        | bool b => cases b <;> decide
      simp [row,bad] at observed
    | some r =>
      simp [row,answer,reads] at observed
      refine ⟨by omega, EndpointMemory.surface_return made specialized ok image (pc := pc) ?_ ?_⟩
      · rw [EndpointMemory.execute,read]; exact ran
      · simp [EndpointMemory.offer,read,row,observed.1]

end Koto.EndpointDriver
